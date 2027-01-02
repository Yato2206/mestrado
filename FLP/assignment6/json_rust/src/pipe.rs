// exercise 13

use std::sync::mpsc::channel;
use std::thread;

use crate::accessor::Accessor;
use crate::check::check;
use crate::eval::eval;
use crate::json::Json;
use crate::schema::{Schema, conforms};
use crate::serialise_deserialise::{deserialise, serialise};

// Stack of each of the three threads. `serialise`, `deserialise` and `eval`
// recurse on the nesting of a value (not on the length of its arrays), and so
// does the drop of a `Json` value. A spawned thread has 2 MB by default, which
// a value nested about few thousand levels deep overflows: the process aborts (the
// remark on recursion depth of example tree_exchange). Besides, `eval` takes
// apart the queued input that it skips, but the serialiser may queue more just
// before a receiver is dropped, and that drop is recursive too. A large stack
// gives room for both. The operating system commits only the part it uses.
const STACK: usize = 64 * 1024 * 1024;

// Starts a scoped thread with a stack of `STACK` bytes. Failing to start it is
// an error of `pipe`, not a panic.
fn spawn<'scope, 'env, T: Send + 'scope>(
    scope: &'scope thread::Scope<'scope, 'env>,
    what: &str,
    body: impl FnOnce() -> T + Send + 'scope,
) -> Result<thread::ScopedJoinHandle<'scope, T>, String> {
    thread::Builder::new()
        .stack_size(STACK)
        .spawn_scoped(scope, body)
        .map_err(|e| format!("cannot start the {what}: {e}"))
}

// Checks that `accessor` conforms to `schema` and that `value` conforms to
// `schema`. If so, evaluates `accessor` on `value`. Three threads, connected
// by JSON channels, serialise the value, evaluate the accessor on the stream,
// and deserialise the result. No thread builds the intermediate values 
// (only the final result is built).
pub fn pipe(accessor: &Accessor, schema: &Schema, value: Json) -> Result<Json, String> {
    check(accessor, schema)?;
    if !conforms(&value, schema) {
        return Err("the value does not conform to the schema".to_string());
    }
    let (sender, receiver) = channel();
    let (result_sender, result_receiver) = channel();
    thread::scope(|scope| {
        spawn(scope, "serialiser", move || serialise(&value, sender))?;
        spawn(scope, "evaluator", move || {
            eval(accessor, receiver, result_sender)
        })?;
        // Does not panic: the two checks above give the requirement of eval,
        // so eval streams a whole value.
        spawn(scope, "deserialiser", move || deserialise(result_receiver))?
            .join()
            .map_err(|_| "the deserialiser failed".to_string())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use Accessor::{End, Field, Index, Map};

    fn array(element: Schema, min: usize) -> Schema {
        Schema::Array(Box::new(element), min)
    }

    #[test]
    fn rejects_what_does_not_conform() {
        let schema = array(Schema::Null, 1);
        let value = Json::Array(vec![Json::Null]);
        let accessor = Index(1, Box::new(End));
        assert!(pipe(&accessor, &schema, value).is_err());
        assert!(pipe(&End, &schema, Json::Array(vec![])).is_err());
    }

    // The evaluator stops at the start of a long value, while the serialiser
    // is still running. A panic in any thread would fail the test.
    #[test]
    fn stops_early_without_panic() {
        let long = Json::Array(vec![Json::Null; 100_000]);
        let value = Json::Array(vec![long.clone(), long]);
        let schema = array(array(Schema::Null, 1), 1);
        let first = Index(0, Box::new(Index(0, Box::new(End))));
        for _ in 0..100 {
            assert_eq!(pipe(&first, &schema, value.clone()), Ok(Json::Null));
        }
    }

    #[test]
    fn map_stops_early_in_each_element() {
        let inner = Json::Array(vec![Json::Bool(true); 1_000]);
        let value = Json::Array(vec![inner; 100]);
        let schema = array(array(Schema::Bool, 1), 0);
        let firsts = Map(Box::new(Index(0, Box::new(End))));
        let expected = Json::Array(vec![Json::Bool(true); 100]);
        assert_eq!(pipe(&firsts, &schema, value), Ok(expected));
    }

    #[test]
    fn field_of_an_object() {
        let value = crate::object([("a", Json::Null), ("b", Json::Bool(true))]);
        let schema = Schema::Object([("a".to_string(), Schema::Null)].into());
        let a = Field("a".to_string(), Box::new(End));
        assert_eq!(pipe(&a, &schema, value), Ok(Json::Null));
    }

    // A value nested 10,000 levels deep overflowed the 2 MB stack of the
    // serialiser and of the deserialiser. The test runs in a thread with a
    // large stack, for building, checking and dropping the value.
    #[test]
    fn deeply_nested_value() {
        const DEPTH: usize = 10_000;
        thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(|| {
                let mut value = Json::Null;
                let mut schema = Schema::Null;
                for _ in 0..DEPTH {
                    value = Json::Array(vec![value]);
                    schema = array(schema, 1);
                }
                assert_eq!(pipe(&End, &schema, value.clone()), Ok(value));
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
