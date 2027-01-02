// exercise 11 b)

// the judgement a : S => S', one case per inference rule.
 
use crate::accessor::Accessor;
use crate::schema::Schema;
 
/// The schema of the result of applying `accessor` to any value that conforms
/// to `schema`, or why the accessor does not conform to the schema.
pub fn check(accessor: &Accessor, schema: &Schema) -> Result<Schema, String> {
    match (accessor, schema) {
        // A-End
        (Accessor::End, _) => Ok(schema.clone()),
        // A-Field
        (Accessor::Field(name, rest), Schema::Object(fields)) => match fields.get(name) {
            Some(field) => check(rest, field),
            None => Err(format!(
                ".{name:?}: the schema does not require an entry {name:?}, \
                 so some objects do not have it"
            )),
        },
        // A-Index
        (Accessor::Index(n, rest), Schema::Array(element, min)) => {
            if n < min {
                check(rest, element)
            } else {
                Err(format!(
                    "[{n}]: some arrays of the schema have only {min} element(s)"
                ))
            }
        }
        // A-Map
        (Accessor::Map(rest), Schema::Array(element, min)) => {
            Ok(Schema::Array(Box::new(check(rest, element)?), *min))
        }
        (Accessor::Field(name, _), _) => Err(format!(
            ".{name:?} applies to objects only, but the schema is {}",
            kind(schema)
        )),
        (Accessor::Index(n, _), _) => Err(format!(
            "[{n}] applies to arrays only, but the schema is {}",
            kind(schema)
        )),
        (Accessor::Map(_), _) => Err(format!(
            "map applies to arrays only, but the schema is {}",
            kind(schema)
        )),
    }
}

// The kind of value that conforms to a schema.
fn kind(schema: &Schema) -> &'static str {
    match schema {
        Schema::Null => "null",
        Schema::Bool => "bool",
        Schema::Number => "number",
        Schema::String => "string",
        Schema::Array(..) => "an array",
        Schema::Object(_) => "an object",
    }
}
 
#[cfg(test)]
mod tests {
    use super::*;
    use Accessor::{End, Field, Index, Map};
 
    fn field(name: &str, a: Accessor) -> Accessor {
        Field(name.to_string(), Box::new(a))
    }
 
    fn index(n: usize, a: Accessor) -> Accessor {
        Index(n, Box::new(a))
    }
 
    fn map(a: Accessor) -> Accessor {
        Map(Box::new(a))
    }
 
    fn object<const N: usize>(fields: [(&str, Schema); N]) -> Schema {
        Schema::Object(fields.map(|(k, s)| (k.to_string(), s)).into())
    }
 
    fn array(element: Schema, min: usize) -> Schema {
        Schema::Array(Box::new(element), min)
    }
 
    fn person() -> Schema {
        let profile = object([("name", Schema::String), ("link", Schema::String)]);
        object([
            ("name", Schema::String),
            ("age", Schema::Number),
            ("languages", array(Schema::String, 0)),
            ("socialProfiles", array(profile, 1)),
        ])
    }
 
    #[test]
    fn accessors_that_conform() {
        let link = field("socialProfiles", index(0, field("link", End)));
        assert_eq!(check(&link, &person()), Ok(Schema::String));
 
        let names = field("socialProfiles", map(field("name", End)));
        assert_eq!(check(&names, &person()), Ok(array(Schema::String, 1)));
 
        assert_eq!(check(&End, &person()), Ok(person()));
    }
 
    #[test]
    fn accessors_that_do_not_conform() {
        for a in [
            field("socialProfiles", index(1, End)),
            field("address", field("city", End)),
            map(End),
            index(0, End),
            field("name", field("first", End)),
            // The array may be empty, yet longer ones have elements.
            field("languages", map(field("x", End))),
        ] {
            assert!(check(&a, &person()).is_err(), "{a:?}");
        }
    }
}
