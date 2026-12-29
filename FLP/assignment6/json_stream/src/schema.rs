// exercise 10

// S ::= null | bool | number | string
//    | array(S, n) | {s1: S1, ..., sk: Sk}
 
use std::collections::BTreeMap;
 
use crate::json::Json;
 
// The whole grammar is defined, although main only builds some of it.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Schema {
    Null,
    Bool,
    Number,
    String,
    /// `array(S, n)`: at least n elements, each conforming to S.
    Array(Box<Schema>, usize),
    /// `{s1: S1, ..., sk: Sk}`: the map keeps the names pairwise distinct.
    Object(BTreeMap<String, Schema>),
}
 
/// Does `value` conform to `schema`?
pub fn conforms(value: &Json, schema: &Schema) -> bool {
    match (schema, value) {
        (Schema::Null, Json::Null)
        | (Schema::Bool, Json::Bool(_))
        | (Schema::Number, Json::Number(_))
        | (Schema::String, Json::String(_)) => true,
        (Schema::Array(element_schema, min), Json::Array(elements)) => {
            elements.len() >= *min && elements.iter().all(|e| conforms(e, element_schema))
        }
        // Entries of the object that the schema does not mention are allowed.
        (Schema::Object(required), Json::Object(fields)) => required.iter().all(|(name, s)| {
            fields.get(name).is_some_and(|field| conforms(field, s))
        }),
        _ => false,
    }
}
 
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{example, object, string};
 
    fn object_schema<const N: usize>(fields: [(&str, Schema); N]) -> Schema {
        Schema::Object(fields.map(|(k, s)| (k.to_string(), s)).into())
    }
 
    fn array_schema(element: Schema, min: usize) -> Schema {
        Schema::Array(Box::new(element), min)
    }
 
    /// The schema Person of the assignment.
    fn person() -> Schema {
        object_schema([
            ("name", Schema::String),
            ("age", Schema::Number),
            ("languages", array_schema(Schema::String, 0)),
            (
                "socialProfiles",
                array_schema(
                    object_schema([("name", Schema::String), ("link", Schema::String)]),
                    1,
                ),
            ),
        ])
    }
 
    #[test]
    fn the_example_is_a_person() {
        assert!(conforms(&example(), &person()));
    }
 
    #[test]
    fn basic_schemas() {
        let values = [Json::Null, Json::Bool(true), Json::Number(1.0), string("a")];
        let schemas = [Schema::Null, Schema::Bool, Schema::Number, Schema::String];
        // A basic value conforms to its own schema, and to no other.
        for (i, value) in values.iter().enumerate() {
            for (j, schema) in schemas.iter().enumerate() {
                assert_eq!(conforms(value, schema), i == j);
            }
        }
    }
 
    #[test]
    fn arrays() {
        let two = Json::Array(vec![Json::Null, Json::Null]);
        assert!(conforms(&two, &array_schema(Schema::Null, 2)));
        assert!(!conforms(&two, &array_schema(Schema::Null, 3)));
        assert!(!conforms(&two, &array_schema(Schema::Bool, 0)));
        assert!(conforms(&Json::Array(vec![]), &array_schema(Schema::Bool, 0)));
    }
 
    #[test]
    fn objects() {
        let value = object([("a", Json::Null), ("b", Json::Bool(true))]);
        // Other entries are allowed; required ones must be there and conform.
        assert!(conforms(&value, &object_schema([("a", Schema::Null)])));
        assert!(conforms(&value, &object_schema([])));
        assert!(!conforms(&value, &object_schema([("c", Schema::Null)])));
        assert!(!conforms(&value, &object_schema([("a", Schema::Bool)])));
        assert!(!conforms(&value, &array_schema(Schema::Null, 0)));
    }
}