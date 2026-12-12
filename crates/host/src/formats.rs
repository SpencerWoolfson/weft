//! CSV and JSON files as a [`Datum`], for `host::decode` to build at a parameter's type
//! (`work/file-input.md` §2, rec 4). The parsing is the `csv` and `serde_json` crates', which
//! handle quoting, escapes and Unicode; this module only says what each value becomes.
//!
//! - **CSV:** the file is a list of rows (`Datum::Row`), and each cell is a `Datum::Cell`, text the
//!   type reads. The first row is a header unless `header` is false: each row keeps its names, so
//!   a struct can take columns by name (`work/struct.md` §3). Every row must have as many cells as
//!   the first.
//! - **JSON:** numbers, strings, Booleans, arrays, objects and `null` map one to one. Only a struct
//!   reads an object, by its field names.

use elaborator::sexp::Error;
use serde_json::Value;

use crate::decode::{Datum, Header};

/// The rows of a CSV file.
pub fn csv(text: &str, header: bool) -> Result<Datum, Error> {
    let mut reader = csv::ReaderBuilder::new().has_headers(header).from_reader(text.as_bytes());
    let names: Header = if header {
        let names = reader.headers().map_err(|e| Error(csv_error(&e)))?;
        Some(names.iter().map(str::to_string).collect())
    } else {
        None
    };
    let mut rows = Vec::new();
    for record in reader.records() {
        let record = record.map_err(|e| Error(csv_error(&e)))?;
        let line = record.position().map_or(0, |p| p.line());
        rows.push(Datum::Row(line, record.iter().map(|cell| Datum::Cell(cell.to_string())).collect(), names.clone()));
    }
    Ok(Datum::List(rows))
}

// The `csv` crate's message, with the line it happened on first.
fn csv_error(e: &csv::Error) -> String {
    match e.kind() {
        csv::ErrorKind::UnequalLengths { pos, expected_len, len } => {
            let line = pos.as_ref().map_or(String::new(), |p| format!("line {}: ", p.line()));
            let cells = if *len == 1 { "cell" } else { "cells" };
            format!("{line}a row of {len} {cells}, but the first row has {expected_len}")
        }
        _ => e.to_string(),
    }
}

/// A JSON document.
pub fn json(text: &str) -> Result<Datum, Error> {
    let value: Value = serde_json::from_str(text).map_err(|e| Error(format!("not valid JSON: {e}")))?;
    Ok(datum(&value))
}

// serde_json stops at 128 levels of nesting, so this recursion stays shallow. Nothing can go
// wrong here: whether a value fits is the type's question, which `decode` asks.
fn datum(value: &Value) -> Datum {
    match value {
        Value::Null => Datum::Null,
        Value::Bool(b) => Datum::Bool(*b),
        Value::Number(n) => match (n.as_i64(), n.as_u64()) {
            (Some(i), _) => Datum::Int(i.into()),
            (None, Some(u)) => Datum::Int(u.into()),
            (None, None) => Datum::Fraction(n.to_string()),
        },
        Value::String(s) => Datum::Text(s.clone()),
        Value::Array(items) => Datum::List(items.iter().map(datum).collect()),
        Value::Object(map) => Datum::Object(map.iter().map(|(k, v)| (k.clone(), datum(v))).collect()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Datum::*;

    fn cells(line: u64, row: &[&str], header: &Header) -> Datum {
        Row(line, row.iter().map(|c| Cell(c.to_string())).collect(), header.clone())
    }

    #[test]
    fn csv_rows_are_rows_of_cells() {
        // A quoted cell may hold a newline, so a row's line is where it starts.
        let text = "name,note\nada,36\n\"Lovelace, A\",\"say \"\"hi\"\"\nagain\"\nlast,1\n";
        // Each row keeps the header's names, for a struct to read by name.
        let h: Header = Some(["name".to_string(), "note".to_string()].into_iter().collect());
        let want = List(vec![
            cells(2, &["ada", "36"], &h),
            cells(3, &["Lovelace, A", "say \"hi\"\nagain"], &h),
            cells(5, &["last", "1"], &h),
        ]);
        assert_eq!(csv(text, true).unwrap(), want);
        assert_eq!(csv("1\n2\n", false).unwrap(), List(vec![cells(1, &["1"], &None), cells(2, &["2"], &None)]));
        assert_eq!(csv("a,b\n", true).unwrap(), List(vec![]));
        assert_eq!(csv("a,b\n1,2\n3\n", true).unwrap_err().0, "line 3: a row of 1 cell, but the first row has 2");
    }

    #[test]
    fn json_maps_one_to_one() {
        let text = r#"[1, -2, 18446744073709551615, 3.0, 1e3, "x", true, null, [[]]]"#;
        let want = List(vec![
            Int(1),
            Int(-2),
            Int(u64::MAX.into()),
            Fraction("3.0".into()),
            Fraction("1000.0".into()),
            Text("x".into()),
            Bool(true),
            Null,
            List(vec![List(vec![])]),
        ]);
        assert_eq!(json(text).unwrap(), want);
        let bad = json("[1,").unwrap_err().0;
        assert!(bad.starts_with("not valid JSON: ") && bad.contains("line 1"), "{bad}");
        assert_eq!(
            json(r#"{"a": 1, "b": {"c": null}}"#).unwrap(),
            Object(vec![("a".into(), Int(1)), ("b".into(), Object(vec![("c".into(), Null)]))])
        );
    }
}
