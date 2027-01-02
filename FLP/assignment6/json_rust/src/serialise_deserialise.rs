// exercise 8

// Arrays and objects are traversed with a loop, so the recursion depth grows
// with the nesting of a value, not with the length of its arrays.

use std::collections::BTreeMap;
use std::sync::mpsc;

use crate::channel::{ElemsC, FieldsC, JsonC};
use crate::json::Json;

// Streams `value` on `sender`. A consumer may drop a receiver to skip part
// of the value. A failed send means that nobody wants that part, so
// `serialise` stops streaming it and carries on with the rest, instead of
// panicking.
pub fn serialise(value: &Json, sender: mpsc::Sender<JsonC>) {
    // The result of the last send of each branch is ignored on purpose.
    match value {
        Json::Null => drop(sender.send(JsonC::Null)),
        Json::Bool(b) => drop(sender.send(JsonC::Bool(*b))),
        Json::Number(n) => drop(sender.send(JsonC::Number(*n))),
        Json::String(s) => drop(sender.send(JsonC::String(s.clone()))),
        Json::Array(elements) => {
            let (mut rest, receiver) = mpsc::channel();
            if sender.send(JsonC::Array(receiver)).is_err() {
                return;
            }
            for element in elements {
                let (head, head_receiver) = mpsc::channel();
                let (tail, tail_receiver) = mpsc::channel();
                if rest
                    .send(ElemsC::Cons(head_receiver, tail_receiver))
                    .is_err()
                {
                    return;
                }
                serialise(element, head);
                rest = tail;
            }
            drop(rest.send(ElemsC::Nil));
        }
        Json::Object(fields) => {
            let (mut rest, receiver) = mpsc::channel();
            if sender.send(JsonC::Object(receiver)).is_err() {
                return;
            }
            for (name, field) in fields {
                let (head, head_receiver) = mpsc::channel();
                let (tail, tail_receiver) = mpsc::channel();
                if rest
                    .send(FieldsC::Cons(name.clone(), head_receiver, tail_receiver))
                    .is_err()
                {
                    return;
                }
                serialise(field, head);
                rest = tail;
            }
            drop(rest.send(FieldsC::Nil));
        }
    }
}

// Reads a value from `receiver`. It does not panic when the sender sends the
// whole value, as `serialise` does, so the `unwrap`s only fail otherwise.
pub fn deserialise(receiver: mpsc::Receiver<JsonC>) -> Json {
    match receiver.recv().unwrap() {
        JsonC::Null => Json::Null,
        JsonC::Bool(b) => Json::Bool(b),
        JsonC::Number(n) => Json::Number(n),
        JsonC::String(s) => Json::String(s),
        JsonC::Array(mut rest) => {
            let mut elements = Vec::new();
            while let ElemsC::Cons(head, tail) = rest.recv().unwrap() {
                elements.push(deserialise(head));
                rest = tail;
            }
            Json::Array(elements)
        }
        JsonC::Object(mut rest) => {
            let mut fields = BTreeMap::new();
            while let FieldsC::Cons(name, head, tail) = rest.recv().unwrap() {
                fields.insert(name, deserialise(head));
                rest = tail;
            }
            Json::Object(fields)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{example, object, string};
    use std::thread;

    /// The property: serialising and deserialising in parallel recovers `v`.
    fn assert_round_trip(v: &Json) {
        let (sender, receiver) = mpsc::channel();
        let received = thread::scope(|scope| {
            scope.spawn(move || serialise(v, sender));
            deserialise(receiver)
        });
        assert_eq!(&received, v);
    }

    #[test]
    fn basic_values() {
        for v in [
            Json::Null,
            Json::Bool(true),
            Json::Bool(false),
            Json::Number(-2.5e10),
            string(""),
            string("olá \"mundo\"\n"),
        ] {
            assert_round_trip(&v);
        }
    }

    #[test]
    fn empty_and_nested_containers() {
        let empty_array = Json::Array(vec![]);
        let empty_object = object([]);
        assert_round_trip(&empty_array);
        assert_round_trip(&empty_object);
        assert_round_trip(&Json::Array(vec![
            empty_array,
            empty_object,
            Json::Array(vec![Json::Null]),
        ]));
    }

    #[test]
    fn assignment_example() {
        assert_round_trip(&example());
    }

    #[test]
    fn long_array() {
        let elements = (0..100_000).map(|i| Json::Number(i.into())).collect();
        assert_round_trip(&Json::Array(elements));
    }

    /// A small pseudo-random generator (xorshift), to avoid dependencies.
    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// A random value with at most `depth` levels of arrays and objects.
    fn random_json(seed: &mut u64, depth: u32) -> Json {
        let kinds = if depth == 0 { 4 } else { 6 };
        match next(seed) % kinds {
            0 => Json::Null,
            1 => Json::Bool(next(seed) & 1 == 0),
            2 => Json::Number((next(seed) % 1000) as f64 / 8.0),
            3 => Json::String(format!("s{}", next(seed) % 100)),
            4 => Json::Array(
                (0..next(seed) % 5)
                    .map(|_| random_json(seed, depth - 1))
                    .collect(),
            ),
            _ => Json::Object(
                (0..next(seed) % 5)
                    .map(|i| (format!("k{i}"), random_json(seed, depth - 1)))
                    .collect(),
            ),
        }
    }

    #[test]
    fn random_values() {
        let mut seed = 0x2026;
        for _ in 0..500 {
            assert_round_trip(&random_json(&mut seed, 4));
        }
    }
}
