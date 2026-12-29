// exercise 13
 
use std::sync::mpsc::channel;
use std::thread;
 
use crate::accessor::Accessor;
use crate::check::check;
use crate::eval::eval;
use crate::json::Json;
use crate::schema::{Schema, conforms};
use crate::serialise_deserialise::{deserialise, serialise};
 
/// Stack of the evaluator. `eval` takes apart the queued input that it skips,
/// but the serialiser may queue more just before a receiver is dropped, and
/// that drop is recursive. A large stack gives room for it.
const EVAL_STACK: usize = 64 * 1024 * 1024;
 
pub fn pipe(accessor: &Accessor, schema: &Schema, value: Json) -> Result<Json, String> {
    check(accessor, schema)?;
    if !conforms(&value, schema) {
        return Err("the value does not conform to the schema".to_string());
    }
    let (sender, receiver) = channel();
    let (result_sender, result_receiver) = channel();
    thread::scope(|scope| {
        scope.spawn(move || serialise(&value, sender));
        thread::Builder::new()
            .stack_size(EVAL_STACK)
            .spawn_scoped(scope, move || eval(accessor, receiver, result_sender))
            .map_err(|e| format!("cannot start the evaluator: {e}"))?;
        // Does not panic: the two checks above give the requirement of eval,
        // so eval streams a whole value.
        scope
            .spawn(move || deserialise(result_receiver))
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
 
    /// The evaluator stops at the start of a long value, while the serialiser
    /// is still running. A panic in any thread would fail the test.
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
}