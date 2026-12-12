//! Native constructors: re-exported from the `net` crate. Compiling them is a reducer-side
//! optimization of how templates expand (`Book::compile_natives` on the load path).

pub use net::native::*;

#[cfg(test)]
mod tests {
    use crate::net::Tracer;
    use crate::singlethread::{boot, reduce, Heap};
    use crate::syntax::load_str;

    struct Count(u64);
    impl Tracer for Count {
        fn interaction(&mut self, _: crate::net::Port, _: crate::net::Port) {
            self.0 += 1;
        }
    }

    // The same book with natives cleared must reduce to the same result. Native plans fuse calls
    // (runtime-notes §5, "Fused calls"), so they may take fewer interactions than the raw template,
    // never more. That fusion changes no count is checked with fusion switched off instead.
    #[test]
    fn native_expand_matches_the_raw_template() {
        let fib = include_str!("../programs/fib.ic").replace("#10u", "#8u");
        for src in [
            "@main = out & @id ~ (#7u out)\n@id = (x x)",
            "@main = out & @add ~ ((#3u #4u) out)\n@add = ((a b) r) & a ~ $(.AD b r)",
            fib.as_str(),
        ] {
            let mut program = load_str(src).unwrap();
            let main = program.id("main").unwrap();
            let (mut net_n, out_n) = boot(&program.book, main);
            let mut count_n = Count(0);
            reduce(&mut net_n, &program.book, &mut count_n);
            let native = (
                program.readback(&net_n, net_n.heap.get(out_n)),
                count_n.0,
            );

            program.book.native.clear();
            let (mut net_r, out_r) = boot(&program.book, main);
            let mut count_r = Count(0);
            reduce(&mut net_r, &program.book, &mut count_r);
            let raw = (
                program.readback(&net_r, net_r.heap.get(out_r)),
                count_r.0,
            );
            assert_eq!(native.0, raw.0, "{src}");
            assert!(native.1 <= raw.1, "{src}: {} interactions native, {} raw", native.1, raw.1);
        }
    }
}
