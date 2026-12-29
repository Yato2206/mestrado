// exercise 7

// The protocol of Exercise 7. Each enum is the one message that a channel
// carries. The Receiver ends inside it carry the rest of the protocol.

use std::sync::mpsc;

/// type JsonC = +{ Null: Skip, Bool: !Bool, Number: !Float,
///                 String: !String, Array: ElemsC, Object: FieldsC }
pub enum JsonC {
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Array(mpsc::Receiver<ElemsC>),
    Object(mpsc::Receiver<FieldsC>),
}

/// type ElemsC = +{ Nil: Skip, Cons: JsonC ; ElemsC }
pub enum ElemsC {
    Nil,
    /// The first element, then the remaining elements.
    Cons(mpsc::Receiver<JsonC>, mpsc::Receiver<ElemsC>),
}

/// type FieldsC = +{ Nil: Skip, Cons: !String ; JsonC ; FieldsC }
pub enum FieldsC {
    Nil,
    /// The name and value of the first field, then the remaining fields.
    Cons(String, mpsc::Receiver<JsonC>, mpsc::Receiver<FieldsC>),
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Streams [true] by hand and reads it back.
    #[test]
    fn one_element_array() {
        let (tx, rx) = mpsc::channel();
        let (elems_tx, elems_rx) = mpsc::channel();
        tx.send(JsonC::Array(elems_rx)).unwrap();

        let (head_tx, head_rx) = mpsc::channel();
        let (tail_tx, tail_rx) = mpsc::channel();
        elems_tx.send(ElemsC::Cons(head_rx, tail_rx)).unwrap();
        head_tx.send(JsonC::Bool(true)).unwrap();
        tail_tx.send(ElemsC::Nil).unwrap();

        let Ok(JsonC::Array(elems)) = rx.recv() else {
            panic!("expected an array");
        };
        let Ok(ElemsC::Cons(head, tail)) = elems.recv() else {
            panic!("expected an element");
        };
        assert!(matches!(head.recv(), Ok(JsonC::Bool(true))));
        assert!(matches!(tail.recv(), Ok(ElemsC::Nil)));
    }
}