// exercise 12

// No `recv` below is unwrapped: a failing `recv` ends the function. The failing
// branches cannot happen when the requirement of `eval` holds: the producer
// sends the whole protocol (so `recv` does not fail), and the value conforms
// to a schema that the accessor was checked against (so it has the expected
// shape, entry and length). Returning, rather than `unwrap`, never panics.
//
// A `send` fails only if the consumer of the result dropped its receiver, that
// is, it does not want that part of the result.

use std::sync::mpsc::{self, channel};

use crate::accessor::Accessor;
use crate::channel::{ElemsC, FieldsC, JsonC};

// Requires: check(accessor, s) == Ok(_), for a schema s
// to which the value read from receiver conforms
pub fn eval(accessor: &Accessor, receiver: mpsc::Receiver<JsonC>, sender: mpsc::Sender<JsonC>) {
    match accessor {
        Accessor::End => copy(receiver, sender),
        Accessor::Field(wanted, next) => {
            // Cannot fail: check only accepts .s on object schemas.
            let Ok(JsonC::Object(mut rest)) = receiver.recv() else {
                return;
            };
            // Cannot reach Nil: the schema requires the entry `wanted`.
            while let Ok(FieldsC::Cons(name, head, tail)) = rest.recv() {
                if name == *wanted {
                    discard(Unread::Fields(tail));
                    return eval(next, head, sender);
                }
                discard(Unread::Json(head));
                rest = tail;
            }
        }
        Accessor::Index(n, next) => {
            // Cannot fail: check only accepts [n] on array schemas.
            let Ok(JsonC::Array(mut rest)) = receiver.recv() else {
                return;
            };
            let mut position = 0;
            // Cannot reach Nil: the array has more than n elements.
            while let Ok(ElemsC::Cons(head, tail)) = rest.recv() {
                if position == *n {
                    discard(Unread::Elems(tail));
                    return eval(next, head, sender);
                }
                discard(Unread::Json(head));
                position += 1;
                rest = tail;
            }
        }
        Accessor::Map(next) => {
            // Cannot fail: check only accepts map on array schemas.
            let Ok(JsonC::Array(rest)) = receiver.recv() else {
                return;
            };
            let (result, result_receiver) = channel();
            if sender.send(JsonC::Array(result_receiver)).is_err() {
                return discard(Unread::Elems(rest));
            }
            for_elements(rest, result, |head, result_head| {
                eval(next, head, result_head)
            });
        }
    }
}

/// Streams the value read from `receiver`, unchanged, on `sender`.
fn copy(receiver: mpsc::Receiver<JsonC>, sender: mpsc::Sender<JsonC>) {
    // Cannot fail: the producer sends the whole value.
    let Ok(message) = receiver.recv() else {
        return;
    };
    match message {
        JsonC::Null => drop(sender.send(JsonC::Null)),
        JsonC::Bool(b) => drop(sender.send(JsonC::Bool(b))),
        JsonC::Number(n) => drop(sender.send(JsonC::Number(n))),
        JsonC::String(s) => drop(sender.send(JsonC::String(s))),
        JsonC::Array(rest) => {
            let (result, result_receiver) = channel();
            if sender.send(JsonC::Array(result_receiver)).is_err() {
                return discard(Unread::Elems(rest));
            }
            for_elements(rest, result, copy);
        }
        JsonC::Object(rest) => {
            let (result, result_receiver) = channel();
            if sender.send(JsonC::Object(result_receiver)).is_err() {
                return discard(Unread::Fields(rest));
            }
            for_fields(rest, result, copy);
        }
    }
}

/// Streams an array on `result`, obtaining each element with `element`.
fn for_elements(
    mut rest: mpsc::Receiver<ElemsC>,
    mut result: mpsc::Sender<ElemsC>,
    element: impl Fn(mpsc::Receiver<JsonC>, mpsc::Sender<JsonC>),
) {
    loop {
        match rest.recv() {
            Ok(ElemsC::Cons(head, tail)) => {
                let (result_head, head_receiver) = channel();
                let (result_tail, tail_receiver) = channel();
                let message = ElemsC::Cons(head_receiver, tail_receiver);
                if result.send(message).is_err() {
                    discard(Unread::Json(head));
                    return discard(Unread::Elems(tail));
                }
                element(head, result_head);
                rest = tail;
                result = result_tail;
            }
            Ok(ElemsC::Nil) => return drop(result.send(ElemsC::Nil)),
            // Cannot happen: the producer sends the whole array.
            Err(_) => return,
        }
    }
}

/// Streams an object on `result`, obtaining each value with `field`.
fn for_fields(
    mut rest: mpsc::Receiver<FieldsC>,
    mut result: mpsc::Sender<FieldsC>,
    field: impl Fn(mpsc::Receiver<JsonC>, mpsc::Sender<JsonC>),
) {
    loop {
        match rest.recv() {
            Ok(FieldsC::Cons(name, head, tail)) => {
                let (result_head, head_receiver) = channel();
                let (result_tail, tail_receiver) = channel();
                let message = FieldsC::Cons(name, head_receiver, tail_receiver);
                if result.send(message).is_err() {
                    discard(Unread::Json(head));
                    return discard(Unread::Fields(tail));
                }
                field(head, result_head);
                rest = tail;
                result = result_tail;
            }
            Ok(FieldsC::Nil) => return drop(result.send(FieldsC::Nil)),
            // Cannot happen: the producer sends the whole object.
            Err(_) => return,
        }
    }
}

/// A part of the input that is not needed.
enum Unread {
    Json(mpsc::Receiver<JsonC>),
    Elems(mpsc::Receiver<ElemsC>),
    Fields(mpsc::Receiver<FieldsC>),
}

/// Drops a part of the input. A producer may be far ahead, leaving a long chain
/// of receivers inside queued messages; dropping the first one would drop the
/// others recursively and overflow the stack. So we take apart, with a loop,
/// what is *already queued*. `try_recv` never waits for the producer.
fn discard(part: Unread) {
    let mut pending = vec![part];
    while let Some(part) = pending.pop() {
        match part {
            Unread::Json(receiver) => match receiver.try_recv() {
                Ok(JsonC::Array(rest)) => pending.push(Unread::Elems(rest)),
                Ok(JsonC::Object(rest)) => pending.push(Unread::Fields(rest)),
                _ => {}
            },
            Unread::Elems(receiver) => {
                if let Ok(ElemsC::Cons(head, tail)) = receiver.try_recv() {
                    pending.push(Unread::Json(head));
                    pending.push(Unread::Elems(tail));
                }
            }
            Unread::Fields(receiver) => {
                if let Ok(FieldsC::Cons(_, head, tail)) = receiver.try_recv() {
                    pending.push(Unread::Json(head));
                    pending.push(Unread::Fields(tail));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::Json;
    use crate::serialise_deserialise::{deserialise, serialise};
    use crate::{example, object, string};
    use Accessor::{End, Field, Index, Map};
    use std::thread;

    fn field(name: &str, a: Accessor) -> Accessor {
        Field(name.to_string(), Box::new(a))
    }

    fn run(a: &Accessor, v: &Json) -> Json {
        let (sender, receiver) = channel();
        let (result, result_receiver) = channel();
        thread::scope(|scope| {
            scope.spawn(move || serialise(v, sender));
            scope.spawn(move || eval(a, receiver, result));
            deserialise(result_receiver)
        })
    }

    #[test]
    fn assignment_examples() {
        let profiles = |a| field("socialProfiles", a);
        let first = profiles(Index(0, Box::new(End)));
        let twitter = object([
            ("name", string("Twitter")),
            ("link", string("https://twitter.com")),
        ]);
        assert_eq!(run(&first, &example()), twitter);

        let names = profiles(Map(Box::new(field("name", End))));
        let expected = Json::Array(vec![string("Twitter"), string("Facebook")]);
        assert_eq!(run(&names, &example()), expected);

        assert_eq!(run(&End, &example()), example());
    }

    /// After finding the entry, eval neither waits for nor accepts more.
    #[test]
    fn reads_only_what_it_needs() {
        let (sender, receiver) = channel();
        let (fields, fields_receiver) = channel();
        let (head, head_receiver) = channel();
        let (tail, tail_receiver) = channel();
        sender.send(JsonC::Object(fields_receiver)).unwrap();
        let message = FieldsC::Cons("a".to_string(), head_receiver, tail_receiver);
        fields.send(message).unwrap();
        head.send(JsonC::Null).unwrap();

        // Nothing is ever sent on `tail`: reading it would block for ever.
        let (result, result_receiver) = channel();
        eval(&field("a", End), receiver, result);
        assert_eq!(deserialise(result_receiver), Json::Null);
        assert!(tail.send(FieldsC::Nil).is_err());
    }

    /// The first element of the result is out before the input is complete.
    #[test]
    fn streams_the_result() {
        let (sender, receiver) = channel();
        let (result, result_receiver) = channel();
        let worker = thread::spawn(move || eval(&Map(Box::new(End)), receiver, result));

        let (elems, elems_receiver) = channel();
        let (head, head_receiver) = channel();
        let (tail, tail_receiver) = channel();
        sender.send(JsonC::Array(elems_receiver)).unwrap();
        elems
            .send(ElemsC::Cons(head_receiver, tail_receiver))
            .unwrap();
        head.send(JsonC::Bool(true)).unwrap();

        let Ok(JsonC::Array(out)) = result_receiver.recv() else {
            panic!("expected an array");
        };
        let Ok(ElemsC::Cons(out_head, out_tail)) = out.recv() else {
            panic!("expected an element");
        };
        assert!(matches!(out_head.recv(), Ok(JsonC::Bool(true))));

        tail.send(ElemsC::Nil).unwrap();
        assert!(matches!(out_tail.recv(), Ok(ElemsC::Nil)));
        worker.join().unwrap();
    }

    /// Skipping long parts that are already queued does not overflow the stack.
    #[test]
    fn skips_long_queued_parts() {
        let long = Json::Array(vec![Json::Null; 100_000]);
        let value = object([("a", long.clone()), ("b", Json::Null), ("c", long)]);
        for a in [field("b", End), field("a", Index(0, Box::new(End)))] {
            let (sender, receiver) = channel();
            serialise(&value, sender); // all of it, before eval starts
            let (result, result_receiver) = channel();
            eval(&a, receiver, result);
            assert_eq!(deserialise(result_receiver), Json::Null);
        }
    }

    /// Many runs, to exercise different interleavings of the threads.
    #[test]
    fn repeated_runs() {
        let elements = (0..50)
            .map(|i| {
                object([
                    ("a", Json::Array(vec![Json::Null; 5])),
                    ("b", Json::Number(i.into())),
                    ("c", example()),
                ])
            })
            .collect();
        let value = Json::Array(elements);
        let expected = Json::Array((0..50).map(|i| Json::Number(i.into())).collect());
        for _ in 0..200 {
            assert_eq!(run(&Map(Box::new(field("b", End))), &value), expected);
        }
    }
}
