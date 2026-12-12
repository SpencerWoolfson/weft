//! End-to-end tests: compile source programs, run the `.ic` output on both runtimes, and compare
//! results and interaction counts with each other, with the hand-written programs and with the
//! reference evaluator.

mod common;

use common::{run, run_applied, run_ic};
use elaborator::sexp::Error;

fn compile(src: &str) -> Result<compiler::Emitted, Error> {
    let (fresh, sexps) = desugar::from_src(src)?;
    let module = elaborator::elaborate_sexps(src, &sexps, &fresh)?;
    compiler::compile_module(module).map_err(|e| Error(e.0))
}

const FIB: &str = "
    (def (fib (n Nat)) Nat
      (match n (0 0) (1 1) (n (+ (fib (- n 1)) (fib (- n 2))))))
    (def (main) Nat (fib 10))
";

const BEP: &str = "
    (def (sum (n Nat)) Nat
      (match n (0 1) (n (let (p (- n 1)) (+ (sum p) (sum p))))))
    (def (main) Nat (sum 10))
";

#[test]
fn fib() {
    for (n, f) in [(0, 0), (1, 1), (2, 1), (10, 55), (20, 6765)] {
        let run = run(&FIB.replace("(fib 10)", &format!("(fib {n})")));
        assert_eq!(run.result, format!("#{f}u"), "fib({n})");
        assert_eq!(run.live, 1, "fib({n}) leaves nothing behind");
    }
}

#[test]
fn compiled_programs_cost_what_the_hand_written_ones_do() {
    let fib = run(&FIB.replace("(fib 10)", "(fib 20)"));
    let hand = run_ic(&include_str!("../../runtime/programs/fib.ic").replace("#10u", "#20u"));
    assert_eq!((fib.result, fib.interactions), (hand.result, hand.interactions));

    let bep = run(BEP);
    let hand = run_ic(include_str!("../../runtime/programs/bep.ic"));
    assert_eq!(bep.result, "#1024u");
    assert_eq!((bep.result, bep.interactions), (hand.result, hand.interactions));
}

#[test]
fn copying_a_function_that_copies() {
    // The program that gives garbage when both DUPs have the same level (runtime-notes §8).
    let src = "
        (def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
        (def (main) Nat (twice (fn (x Nat) (+ x x)) 3))
    ";
    assert_eq!(run(src).result, "#12u");
    // The λ above captures nothing, so lowering lifts it into a definition and `twice` copies a
    // pointer to it (step 4 of `work/quantities.md`). A definition passed as a value is a pointer
    // too. A partial application such as `(add 5)` is a closure, which the checker no longer lets
    // `twice` copy.
    let src = "
        (def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
        (def (add5 (b Nat)) Nat (+ 5 b))
        (def (main) Nat (twice add5 (twice add5 1)))
    ";
    assert_eq!(run(src).result, "#21u");
}

#[test]
fn bools_pairs_and_nested_matches() {
    let src = "
        (def (even (n Nat)) Bool (match n (0 true) (n (odd (- n 1)))))
        (def (odd (n Nat)) Bool (match n (0 false) (n (even (- n 1)))))
        (def (main) Bool (even 7))
    ";
    assert_eq!(run(src).result, "#false");
    let src = "
        (def (swap (p (Pair Nat Bool))) (Pair Bool Nat) (let ((a b) p) (pair b a)))
        (def (main) (Pair Bool Nat) (swap (pair 4 true)))
    ";
    let swapped = run(src);
    assert_eq!(swapped.result, "(#true #4u)");
    assert_eq!(swapped.live, 2, "the probe and the pair's CON");
    let src = "
        (def (clamp (x Nat) (hi Nat)) Nat (+ 0 (if (< hi x) hi (match x (0 1) (_ x)))))
        (def (main) Nat (pair (clamp 9 5) (pair (clamp 0 5) (clamp 3 5))))
    ";
    assert!(compile(src).is_err(), "main's type says Nat, but it returns a pair");
    let src = src.replace("(def (main) Nat", "(def (main) (Pair Nat (Pair Nat Nat))");
    assert_eq!(run(&src).result, "(#5u (#1u #3u))");
}

#[test]
fn arrays() {
    assert_eq!(run("(def (main) Nat (get (array 3) 1))").result, "#0u");
    assert_eq!(run("(def (main) Nat (len (array 3 7)))").result, "#3u");
    assert_eq!(run("(def (main) Nat (get (push (array 2 7) 9) 2))").result, "#9u");
    assert_eq!(run("(def (main) Nat (get (set (array 2 0) 1 4) 1))").result, "#4u");
    let src = "
        (def (main) (Pair Nat Nat)
          (let ((v a) (pop (push (push (array 0 0) 3) 5)))
            (pair v (len a))))
    ";
    assert_eq!(run(src).result, "(#5u #1u)");
    // Two uses copy the handle. `get` and `len` each consume one copy.
    assert_eq!(run("(def (main) Nat (let (ω a (array 2 1)) (+ (get a 0) (len a))))").result, "#3u");
    // The λ's `set` reaches stage 2 (index and value parked) before the λ is copied, so the copy
    // goes through `copy_parked`. Each copy then writes its own array.
    let src = "(def (main) Nat
      (let (ω f (fn (a Array) (set a 1 4)))
        (+ (get (f (array 2)) 1) (* 10 (get (f (array 3 7)) 2)))))";
    assert_eq!(run(src).result, "#74u");
    // `set` on a String replaces one Unicode scalar; `é` is two bytes and `x` is one.
    assert_eq!(run("(def (main) Nat (get (set \"a\u{e9}c\" 1 120) 1))").result, "#120u");
}

#[test]
fn streams() {
    assert_eq!(run("(def (main) Stream (end))").result, "*");
    assert_eq!(run("(def (main) Stream (link 1 (link 2 (end))))").result, "(#1u (#2u *))");
    // The host supplies the input plug. `(link 0 in)` puts a zero in front of that stream.
    let prepend = "(def (main (in Stream)) Stream (link 0 in))";
    assert_eq!(run_applied(prepend, &[1, 2]), "(#0u (#1u (#2u *)))");
    assert_eq!(run_applied(prepend, &[]), "(#0u *)");
    // One cell comes off. The tail is the rest of the chain, so this is not a recursive walk.
    let head = "(def (main (in Stream)) Nat (let ((x _) in) x))";
    assert_eq!(run_applied(head, &[7, 8]), "#7u");
    let tail = "(def (main (in Stream)) Stream (let ((_ xs) in) xs))";
    assert_eq!(run_applied(tail, &[7, 8, 9]), "(#8u (#9u *))");
    // `(print n)` is a stream cell. `(read in)` takes one cell off the host's input.
    assert_eq!(run("(def (main) Stream (print 1 (print 2)))").result, "(#1u (#2u *))");
    let echo = "(def (main (in Stream)) Stream (let ((n s) (read in)) (print n s)))";
    assert_eq!(run_applied(echo, &[4, 5]), "(#4u (#5u *))");
}

// Two programs that sort these values, and the readback of the sorted values: `(sort e …)` on the
// values, and `(sort v)` on a vector of them. One value can only be sorted as a vector, since
// `(sort e)` sorts a vector.
fn sort_programs(values: &[u32]) -> (Vec<String>, String) {
    let args = values.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ");
    let ty = format!("(Vec {} Nat)", values.len());
    let mut sorted = values.to_vec();
    sorted.sort();
    let mut items = sorted.iter().rev().map(|v| format!("#{v}u"));
    let last = items.next().unwrap();
    let expected = items.fold(last, |rest, v| format!("({v} {rest})"));
    let mut programs = vec![format!("(def (main) {ty} (let (v (vec {args})) (sort v)))")];
    if values.len() > 1 {
        programs.push(format!("(def (main) {ty} (sort {args}))"));
    }
    (programs, expected)
}

#[test]
fn the_sort_macro_builds_a_sorting_network() {
    // 1 to 8 and 16 are stored networks, and the other sizes are built from smaller ones. 32 is 217
    // nested `let`s and 64 is over 600, which overflowed a test thread's 2 MB stack until each
    // recursive pass grew its stack with `deep` (`lib.rs`).
    for n in [1, 2, 3, 4, 5, 8, 9, 12, 16, 24, 32, 64] {
        let descending: Vec<u32> = (0..n).rev().collect();
        let scrambled: Vec<u32> = (0..n).map(|i| (i * 7 + 3) % 5).collect(); // with repeats
        for values in [descending, scrambled] {
            let (programs, expected) = sort_programs(&values);
            for src in programs {
                assert_eq!(run(&src).result, expected, "{src}");
            }
        }
    }
}

#[test]
fn the_sort_macro_computes_each_argument_once() {
    // A comparator reads each input twice. Binding the arguments first means `(fib 15)` runs once,
    // so sorting it costs as much as computing it plus a constant, not twice as much.
    let alone = run(&FIB.replace("(fib 10)", "(fib 15)")).interactions;
    let sorted = run(&FIB.replace("(def (main) Nat (fib 10))", "(def (main) (Vec 2 Nat) (sort (fib 15) 1))"));
    assert_eq!(sorted.result, "(#1u #610u)");
    assert!(sorted.interactions < alone + 50, "{} against {alone}", sorted.interactions);
}

#[test]
fn the_sort_macro_does_not_capture_names() {
    // The names `sort` binds start with a prefix found nowhere in the source, so a variable that
    // looks like one of them is still the program's own.
    let src = "(def (main) (Vec 2 Nat) (let (_s0_0_0 5) (sort _s0_0_0 1)))";
    assert_eq!(run(src).result, "(#1u #5u)");
    // It can't be bound, and it sorts expressions that use variables.
    assert!(compile("(def (f (sort Nat)) Nat sort) (def (main) Nat 0)").is_err());
    let src = "
        (def (sort3 (a Nat) (b Nat) (c Nat)) (Vec 3 Nat) (sort (+ a c) b (sort a 0)))
    ";
    assert!(compile(src).is_err(), "the inner sort returns a vector, which min can't compare");
    let src = "
        (def (sort3 (a Nat) (b Nat) (c Nat)) (Vec 3 Nat) (sort (+ a c) b a))
        (def (main) (Vec 3 Nat) (sort3 4 9 2))
    ";
    assert_eq!(run(src).result, "(#4u (#6u #9u))");
}

#[test]
fn implicit_parameters_are_inferred_from_the_arguments() {
    // `swap` is generic in two lengths. Its call infers n = 2 and m = 1 from the vectors it is
    // given, so `b` is known to be a `(Vec 2 Nat)`, and `(sort b)` can build its network.
    let src = "
        (def (swap (? n Nat) (? m Nat) (p (Pair (Vec n Nat) (Vec m Nat)))) (Pair (Vec m Nat) (Vec n Nat))
          (let ((a b) p) (pair b a)))
        (def (main) (Pair Nat (Vec 2 Nat))
          (let ((a b) (swap (pair (vec 9 3) (vec 4)))) (pair a (sort b))))
    ";
    assert_eq!(run(src).result, "(#4u (#3u #9u))");
    // A generic function can be passed along and applied to vectors of different lengths.
    let src = "
        (def (id (? n Nat) (v (Vec n Nat))) (Vec n Nat) v)
        (def (main) (Pair (Vec 3 Nat) Nat) (pair (sort (id (vec 3 1 2))) (id 5)))
    ";
    assert_eq!(run(src).result, "((#1u (#2u #3u)) #5u)");
}

#[test]
fn lambdas_need_no_annotation_where_their_type_is_known() {
    let src = "
        (def (twice (ω f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
        (def (app (? n Nat) (f (-> (Vec n Nat) (Vec n Nat))) (v (Vec n Nat))) (Vec n Nat) (f v))
        (def (main) (Pair Nat (Vec 3 Nat))
          (pair (twice (fn y (+ y 10)) 1) (app (fn w (sort w)) (vec 3 1 2))))
    ";
    assert_eq!(run(src).result, "(#21u (#1u (#2u #3u)))");
}

#[test]
fn generic_definitions_take_vectors_apart() {
    let src = "
        (def (cons (? n Nat) (x Nat) (v (Vec n Nat))) (Vec (+ n 1) Nat) (pair x v))
        (def (head (? n Nat) (v (Vec (+ n 1) Nat))) Nat (let ((a _) v) a))
        (def (tail (? n Nat) (v (Vec (+ n 1) Nat))) (Vec n Nat) (let ((_ rest) v) rest))
        (def (second (? n Nat) (v (Vec (+ n 2) Nat))) Nat (head (tail v)))
        (def (main) (Pair Nat (Pair Nat (Vec 3 Nat)))
          (pair (head (cons 5 (vec 3 1 2)))
                (pair (second (vec 7 8 9)) (sort (tail (cons 9 (vec 3 1 2)))))))
    ";
    assert_eq!(run(src).result, "(#5u (#8u (#1u (#2u #3u))))");
}

// Insertion sort, written in the language. Both definitions match on the length n, so each is a
// template, and specialization makes a copy for every length from n down to 1.
const INSERTION_SORT: &str = "
    (def (insert (? n Nat) (x Nat) (v (Vec n Nat))) (Vec (+ n 1) Nat)
      (match n
        (1 (pair (min x v) (max x v)))
        (m (let ((a rest) v) (pair (min x a) (insert (max x a) rest))))))
    (def (isort (? n Nat) (v (Vec n Nat))) (Vec n Nat)
      (match n
        (1 v)
        (m (let ((a rest) v) (insert a (isort rest))))))
";

#[test]
fn insertion_sort_specializes_into_a_sorting_network() {
    for n in [1u32, 2, 3, 4, 5, 8, 12] {
        let values: Vec<u32> = (0..n).map(|i| (i * 7 + 3) % 5).collect();
        let args = values.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ");
        let src = format!("{INSERTION_SORT} (def (main) (Vec {n} Nat) (isort (vec {args})))");
        let mut sorted = values.clone();
        sorted.sort();
        let mut items = sorted.iter().rev().map(|v| format!("#{v}u"));
        let last = items.next().unwrap();
        assert_eq!(run(&src).result, items.fold(last, |rest, v| format!("({v} {rest})")), "n = {n}");
        // There is one copy of `insert` for each length from 1 to n - 1, with one comparator each.
        // Copies are called many times: the program unrolls into the n(n - 1)/2 comparators of the
        // network only as its `REF`s expand at run time.
        let text = compile(&src).unwrap().text();
        assert_eq!(text.matches(".MN").count() as u32, n - 1, "n = {n}:\n{text}");
    }
}

#[test]
fn a_template_is_copied_for_each_length_it_needs() {
    // `f` sorts a vector of length n, so it is a template; `g` calls it at g's own n, so it is one too.
    let src = "
        (def (f (? n Nat) (v (Vec n Nat))) (Vec n Nat) (sort v))
        (def (g (? n Nat) (v (Vec n Nat))) (Vec n Nat) (f v))
        (def (main) (Pair (Vec 3 Nat) (Vec 2 Nat)) (pair (g (vec 3 1 2)) (f (vec 9 4))))
    ";
    assert_eq!(run(src).result, "((#1u (#2u #3u)) (#4u #9u))");
    let text = compile(src).unwrap().text();
    for copy in ["@f.len3", "@f.len2", "@g.len3"] {
        assert!(text.contains(copy), "no {copy} in\n{text}");
    }
}

#[test]
fn a_template_must_call_itself_at_smaller_lengths() {
    let src = "
        (def (stuck (? n Nat) (v (Vec n Nat))) (Vec n Nat) (match n (1 v) (m (stuck v))))
        (def (main) (Vec 3 Nat) (stuck (vec 1 2 3)))
    ";
    let error = compile(src).unwrap_err().0;
    assert!(error.contains("`stuck` calls itself at lengths [3], which are not smaller"), "{error}");
}

#[test]
fn vectors_are_taken_apart_like_pairs() {
    // A vector of 3 is its first value and a vector of 2; a vector of 2 is two values.
    let src = "
        (def (main) Nat
          (let ((a rest) (vec 1 2 3)) (let ((b c) rest) (+ a (+ b c)))))
    ";
    assert_eq!(run(src).result, "#6u");
}

#[test]
fn a_comparator_sorts_two_nats() {
    // Each input is copied: one copy meets `.MN`, the other `.MX`.
    let src = "
        (def (sort2 (a Nat) (b Nat)) (Pair Nat Nat)
          (pair (min a b) (max a b)))
        (def (main) (Pair Nat Nat) (sort2 4 1))
    ";
    assert_eq!(run(src).result, "(#1u #4u)");
    let src = src.replace("(sort2 4 1)", "(sort2 3 3)");
    assert_eq!(run(&src).result, "(#3u #3u)");
    // `up` chooses the side: true puts the smaller first, false the larger.
    let src = "
        (def (sort2 (a Nat) (b Nat) (up Bool)) (Pair Nat Nat)
          (if up (pair (min a b) (max a b)) (pair (max a b) (min a b))))
        (def (main) (Pair Nat Nat) (sort2 4 1 true))
    ";
    assert_eq!(run(src).result, "(#1u #4u)");
    let src = src.replace("(sort2 4 1 true)", "(sort2 4 1 false)");
    assert_eq!(run(&src).result, "(#4u #1u)");
}

#[test]
fn utf8_strings() {
    // é is one scalar and two bytes. A following combining mark is a second scalar.
    assert_eq!(run("(def (main) Nat (len \"é\"))").result, "#1u");
    assert_eq!(run("(def (main) Nat (len \"e\\u{301}\"))").result, "#2u");
    assert_eq!(run("(def (main) Nat (get \"é\" 0))").result, "#233u");
    assert_eq!(run("(def (main) String (cat \"a\" \"b\"))").result, "\"ab\"");
    assert_eq!(run("(def (main) Lines (println \"hi\" (println \"there\")))").result, "(\"hi\" (\"there\" *))");
}

#[test]
fn main_is_required() {
    assert!(compile("(def (f) Nat 1)").unwrap_err().0.contains("no `main` definition"));
    // `main`'s parameters are its input: data, or a Stream or Lines, never a function.
    let input = "1:1: `main`'s parameters are its input";
    assert!(compile("(def (main (f (-> Nat Nat))) Nat (f 1))").unwrap_err().0.contains(input));
}

// Still ignored: a REF left in the result is never expanded (runtime-notes §9).

#[test]
#[ignore = "open question in runtime-notes.md §9: a REF in the result is never expanded"]
fn a_definition_in_the_result_is_expanded() {
    // The net ends as `@k`, because a REF expands only when it meets a principal port.
    assert_eq!(run("(def (k) Nat 4)\n(def (main) Nat k)").result, "#4u");
}

#[test]
fn copying_a_copy_of_a_function_costs_the_same_on_both_runtimes() {
    // h's copier copies the λ, and k's copier copies one of those copies. Both runtimes take
    // the same number of interactions (Spencer, 2026-11-13, A1: eager copy only for OPE operands).
    run("(def (main) Nat (let (ω h (fn (x Nat) 7)) (let (ω k h) (+ (h 0) (+ (k 1) (k 2))))))");
}

// `constants.rs`: a literal passed for a parameter the recursion never changes gets a copy of the
// definition with the literal put in. The cases where it must not fire are checked too.
#[test]
fn constant_arguments() {
    let text = |src: &str| compile(src).unwrap_or_else(|e| panic!("{e}")).text();

    // n is invariant and a literal at the call; j changes, so its literal stays an argument.
    let count = "(def (count (j Nat) (n Nat)) Nat (if (< j n) (count (+ j 1) n) j))
                 (def (main) Nat (count 0 7))";
    assert!(text(count).contains("@count.c1_7 ~ (#0u"), "{}", text(count));
    assert_eq!(run(count).result, "#7u");

    // When every parameter is invariant and passed a literal, the copy still keeps a dummy `_`
    // (broader constants, Spencer 2026-11-13: may fix the first / only argument too).
    let closed = "(def (go (b Bool)) Nat (if b 1 (go b)))
                  (def (main) Nat (go true))";
    let closed_text = text(closed);
    assert!(
        closed_text.contains("@go.c0_true ~ (#0u"),
        "fully specialized call uses a dummy arg so assemble can wire the result: {closed_text}"
    );
    assert_eq!(run(closed).result, "#1u");

    // Surplus args after a fully specialized call apply the result; the dummy stays first.
    let apply = "(def (wrap (b Bool)) (-> Nat Nat) (fn (x Nat) x))
                 (def (main) Nat ((wrap true) 9))";
    assert!(text(apply).contains("@wrap.c0_true ~ (#0u"), "{}", text(apply));
    assert_eq!(run(apply).result, "#9u");

    // A literal it now passes on specializes the next definition too.
    let outer = "(def (count (j Nat) (n Nat)) Nat (if (< j n) (count (+ j 1) n) j))
                 (def (twice (j Nat) (n Nat)) Nat (+ (count j n) (count (+ j 1) n)))
                 (def (main) Nat (twice 0 5))";
    assert!(text(outer).contains("@count.c1_5"), "{}", text(outer));
    assert_eq!(run(outer).result, "#10u");

    // A `let` that rebinds n hides the parameter, so the recursion passes a different n.
    let rebound = "(def (f (j Nat) (n Nat)) Nat (if (< j n) (let (n (+ n 1)) (f (+ j 2) n)) j))
                   (def (main) Nat (f 0 3))";
    assert!(!text(rebound).contains("@f.c"), "{}", text(rebound));
    assert_eq!(run(rebound).result, "#6u");

    // A partial application of f inside f could be called with anything: nothing is invariant.
    let partial = "(def (f (n Nat) (k Nat)) Nat (match n (0 k) (m (let (h (f (- m 1))) (h k)))))
                   (def (main) Nat (f 3 5))";
    assert!(!text(partial).contains("@f.c"), "{}", text(partial));
    assert_eq!(run(partial).result, "#5u");

    // A Bool literal works the same way.
    let flag = "(def (pick (b Bool) (j Nat)) Nat (match j (0 (if b 1 2)) (m (pick b (- m 1)))))
                (def (main) Nat (pick true 4))";
    assert!(text(flag).contains("@pick.c0_true"), "{}", text(flag));
    assert_eq!(run(flag).result, "#1u");
}

// Every operator on Nats and Bools, on both runtimes, checked against the evaluator. `>`, `<=`, `>=`,
// `!=` and `not` are written with `<`, `==` and `== false` by the syntax stage.
#[test]
fn operators() {
    let nat = |e: &str| run(&format!("(def (main) Nat {e})")).result;
    let bool_ = |e: &str| run(&format!("(def (main) Bool {e})")).result;
    assert_eq!(nat("(/ 17 5)"), "#3u");
    assert_eq!(nat("(% 17 5)"), "#2u");
    assert_eq!(nat("(& 12 10)"), "#8u");
    assert_eq!(nat("(| 12 10)"), "#14u");
    assert_eq!(nat("(^ 12 10)"), "#6u");
    assert_eq!(nat("(<< 3 4)"), "#48u");
    assert_eq!(nat("(>> 48 4)"), "#3u");
    // A shift's count is taken mod 32, as in the net.
    assert_eq!(nat("(<< 1 33)"), "#2u");
    for (e, want) in [
        ("(and true false)", false),
        ("(and true true)", true),
        ("(or false true)", true),
        ("(or false false)", false),
        ("(not false)", true),
        ("(> 3 2)", true),
        ("(> 2 2)", false),
        ("(<= 2 2)", true),
        ("(<= 3 2)", false),
        ("(>= 2 3)", false),
        ("(>= 3 3)", true),
        ("(!= 2 3)", true),
        ("(!= true true)", false),
    ] {
        assert_eq!(bool_(e), format!("#{want}"), "{e}");
    }
    // Operands are computed, not only literals.
    let src = "(def (f (x Nat) (y Nat)) Bool (and (< x y) (!= (% y x) 0)))
               (def (main) Bool (f 4 10))";
    assert_eq!(run(src).result, "#true");

    // `and` and `or` take Bools, and the bitwise operators take Nats.
    assert!(compile("(def (main) Bool (and 1 true))").is_err());
    assert!(compile("(def (main) Nat (& true 1))").is_err());
}

// A constructor without fields can be written `Nil` or `(Nil)`.
#[test]
fn nullary_constructor_in_parentheses() {
    let src = "(data List (Nil) (Cons Nat List))
               (def (size (xs List)) Nat (match xs ((Nil) 0) ((Cons _ rest) (+ 1 (size rest)))))
               (def (main) Nat (size (Cons 1 (Cons 2 (Nil)))))";
    assert_eq!(run(src).result, "#2u");
}

// Zero-parameter defs: bare `foo` and `(foo)` both expand (gap-closing C1).
#[test]
fn nullary_definition_call() {
    assert_eq!(run("(def (foo) Nat 42) (def (main) Nat (foo))").result, "#42u");
    assert_eq!(run("(def (foo) Nat 42) (def (main) Nat foo)").result, "#42u");
}

// String content equality (gap-closing C2).
#[test]
fn string_equality() {
    assert_eq!(run(r#"(def (main) Bool (== "aa" "aa"))"#).result, "#true");
    assert_eq!(run(r#"(def (main) Bool (== "aa" "ab"))"#).result, "#false");
    assert_eq!(run(r#"(def (main) Bool (== "é" "é"))"#).result, "#true");
    assert_eq!(
        run(r#"(def (main) Bool (== (cat "a" "b") "ab"))"#).result,
        "#true"
    );
}

// `+` and `*` on Nat are checked (`.CA`, `.CM`): a result past 2^32 - 1 is an error, not a wrap.
#[test]
#[should_panic(expected = "overflow")]
fn nat_addition_overflow_is_an_error() {
    run("(def (main) Nat (+ 4294967295 1))");
}

#[test]
#[should_panic(expected = "overflow")]
fn nat_multiplication_overflow_is_an_error() {
    run("(def (main) Nat (* 65536 65536))");
}

// W32: 32 bits with no sign. Literals take a `w`; `(w32 n)` and `(natu w)` keep the bits. Readback
// prints the runtime's I32 kind, so a W32 prints signed for now.
#[test]
fn w32_literals_and_conversions() {
    let main = |ty: &str, body: &str| run(&format!("(def (main) {ty} {body})")).result;
    assert_eq!(main("Nat", "(natu (w32 7))"), "#7u");
    assert_eq!(main("Nat", "(natu -1w)"), "#4294967295u");
    assert_eq!(main("Nat", "(natu 4294967295w)"), "#4294967295u", "the same bits as -1w");
    assert_eq!(main("W32", "(w32 (natu -2147483648w))"), "#-2147483648");
    assert_eq!(main("(Pair W32 Nat)", "(let (x -3w) (pair (w32 (natu x)) (natu x)))"), "(#-3 #4294967293u)");
}

#[test]
fn w32_errors() {
    let err = |src: &str| compile(src).err().map(|e| e.0).unwrap_or_default();
    assert!(err("(def (main) Nat -3)").contains("write `-3w`"));
    assert!(err("(def (main) W32 4294967296w)").contains("is not a W32"));
    assert!(err("(def (main) W32 7)").contains("W32"), "a bare literal is a Nat");
    assert!(err("(def (main) W32 (+ 1w 2w))").contains("write `+u` or `+s`, or `+%` to wrap"));
    assert!(err("(def (main) Bool (< 1w 2w))").contains("write `<u` or `<s`"));
    assert!(err("(def (main) W32 (+u 1w 2))").contains("W32"), "no mixing Nat and W32");
}

// W32 operations: the same bits give different answers when the op reads them differently.
#[test]
fn w32_operations() {
    let w = |body: &str| run(&format!("(def (main) W32 {body})")).result;
    let b = |body: &str| run(&format!("(def (main) Bool {body})")).result;
    // -1w is 2^32 - 1 read unsigned.
    assert_eq!((b("(<s -1w 0w)"), b("(<u -1w 0w)")), ("#true".into(), "#false".into()));
    assert_eq!((b("(>s 0w -1w)"), b("(>=u -1w 0w)"), b("(<=s -1w -1w)")), ("#true".into(), "#true".into(), "#true".into()));
    assert_eq!((w("(mins -1w 1w)"), w("(minu -1w 1w)")), ("#-1".into(), "#1".into()));
    assert_eq!((w("(maxs -1w 1w)"), w("(maxu -1w 1w)")), ("#1".into(), "#-1".into()));
    assert_eq!((w("(/s -7w 2w)"), w("(%s -7w 2w)")), ("#-3".into(), "#-1".into()));
    assert_eq!((w("(/u -2w 2w)"), w("(%u 7w 4w)")), ("#2147483647".into(), "#3".into()));
    assert_eq!((w("(>>s -8w 1w)"), w("(>>u -8w 1w)")), ("#-4".into(), "#2147483644".into()));
    // Wrapping ops are the same bits either way.
    assert_eq!((w("(+% -1w 2w)"), w("(-% 0w 1w)"), w("(*% 65536w 65536w)")), ("#1".into(), "#-1".into(), "#0".into()));
    // Checked ops: -1 + 1 fits signed; 2^31 - 1 + 1 fits unsigned.
    assert_eq!((w("(+s -1w 1w)"), w("(+u 2147483647w 1w)")), ("#0".into(), "#-2147483648".into()));
    assert_eq!((w("(-s 0w 1w)"), w("(*s -3w 7w)")), ("#-1".into(), "#-21".into()));
    // The sign-free ops.
    assert_eq!((w("(& -1w 12w)"), w("(| 1w 2w)"), w("(^ -1w 1w)"), w("(<< 1w 31w)")), ("#12".into(), "#3".into(), "#-2".into(), "#-2147483648".into()));
    assert_eq!((b("(== -1w 4294967295w)"), b("(!= 1w 2w)")), ("#true".into(), "#true".into()));
}

#[test]
#[should_panic(expected = "overflow")]
fn w32_signed_overflow_is_an_error() {
    run("(def (main) W32 (+s 2147483647w 1w))");
}

#[test]
#[should_panic(expected = "overflow")]
fn w32_unsigned_overflow_is_an_error() {
    run("(def (main) W32 (-u 0w 1w))");
}

#[test]
fn cond_and_foldl_sugar() {
    assert_eq!(
        run("
            (def (main) Nat
              (cond ((< 1 0) 0) ((< 1 2) 1) (else 2)))
        ")
        .result,
        "#1u"
    );
    assert_eq!(
        run("
            (data List (Nil) (Cons Nat List))
            (def (main) Nat
              (foldl + 0 (Cons 1 (Cons 2 (Cons 3 Nil)))))
        ")
        .result,
        "#6u"
    );
    assert_eq!(
        run("
            (data List (Nil) (Cons Nat List))
            (def (main) Nat
              (foldr - 0 (Cons 3 (Cons 2 (Cons 1 Nil)))))
        ")
        .result,
        "#2u"
    );
}

#[test]
fn hyphenated_names_run() {
    assert_eq!(
        run("
            (def (alpha-beta (n Nat)) Nat (+ n 1))
            (def (main) Nat (alpha-beta 41))
        ")
        .result,
        "#42u"
    );
}

#[test]
fn sugar_type_errors_mention_markers() {
    let err = |src: &str| compile(src).unwrap_err().0;
    let msg = err("(def (main) Nat (sort true 1))");
    assert!(
        msg.contains("in expansion of (sort 2)") && msg.contains("Bool"),
        "{msg}"
    );
}
