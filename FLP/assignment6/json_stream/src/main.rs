mod json;
mod channel;
mod serialise_deserialise;
mod accessor;
mod schema;
mod check;
mod eval;
mod pipe;
#[cfg(test)]
mod property;

use std::sync::mpsc;
use std::thread;

use json::Json;
use serialise_deserialise::{deserialise, serialise};
use accessor::Accessor;
use schema::Schema;
use pipe::pipe;

fn string(s: &str) -> Json {
    Json::String(s.to_string())
}
 
fn object<const N: usize>(fields: [(&str, Json); N]) -> Json {
    Json::Object(fields.map(|(k, v)| (k.to_string(), v)).into())
}
 
/// The value of the assignment.
fn example() -> Json {
    object([
        ("name", string("Jason Ray")),
        ("profession", string("Software Engineer")),
        ("age", Json::Number(31.0)),
        (
            "address",
            object([
                ("city", string("New York")),
                ("postalCode", Json::Number(64780.0)),
                ("Country", string("USA")),
            ]),
        ),
        (
            "languages",
            Json::Array(vec![
                string("Java"),
                string("Node.js"),
                string("JavaScript"),
                string("JSON"),
            ]),
        ),
        (
            "socialProfiles",
            Json::Array(vec![
                object([
                    ("name", string("Twitter")),
                    ("link", string("https://twitter.com")),
                ]),
                object([
                    ("name", string("Facebook")),
                    ("link", string("https://www.facebook.com")),
                ]),
            ]),
        ),
    ])
}
 
fn main() {
    let value = example();
    let (sender, receiver) = mpsc::channel();
    let received = thread::scope(|scope| {
        scope.spawn(|| serialise(&value, sender));
        deserialise(receiver)
    });
    println!("{received:#?}");
    println!("Received the same value: {}", received == value);
 
    // ."socialProfiles" map ."name" end
    let name = Accessor::Field("name".to_string(), Box::new(Accessor::End));
    let names = Accessor::Field(
        "socialProfiles".to_string(),
        Box::new(Accessor::Map(Box::new(name))),
    );
    let profile = Schema::Object([("name".to_string(), Schema::String)].into());
    let profiles = Schema::Array(Box::new(profile), 1);
    let schema = Schema::Object([("socialProfiles".to_string(), profiles)].into());
    match pipe(&names, &schema, value) {
        Ok(result) => println!("Names of the social profiles: {result:?}"),
        Err(error) => println!("Error: {error}"),
    }
}
 
#[cfg(test)]
mod tests {
    use super::*;
 
    #[test]
    fn field_order_is_irrelevant() {
        let a = object([("x", Json::Null), ("y", Json::Bool(true))]);
        let b = object([("y", Json::Bool(true)), ("x", Json::Null)]);
        assert_eq!(a, b);
    }
 
    #[test]
    fn element_order_matters() {
        let a = Json::Array(vec![Json::Null, Json::Bool(true)]);
        let b = Json::Array(vec![Json::Bool(true), Json::Null]);
        assert_ne!(a, b);
    }
}