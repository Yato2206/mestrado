// Exercise 14: if a : S => S' and v conforms to S, then pipe returns the same
// value as the in-memory evaluation, and that value conforms to S'.

use std::collections::BTreeMap;

use crate::accessor::Accessor;
use crate::check::check;
use crate::json::Json;
use crate::pipe::pipe;
use crate::schema::{Schema, conforms};

/// Evaluates an accessor on an in-memory value. None if it does not apply.
fn evaluate(accessor: &Accessor, value: &Json) -> Option<Json> {
    match (accessor, value) {
        (Accessor::End, v) => Some(v.clone()),
        (Accessor::Field(name, a), Json::Object(fields)) => evaluate(a, fields.get(name)?),
        (Accessor::Index(n, a), Json::Array(elements)) => evaluate(a, elements.get(*n)?),
        (Accessor::Map(a), Json::Array(elements)) => {
            let results: Option<Vec<Json>> = elements.iter().map(|e| evaluate(a, e)).collect();
            results.map(Json::Array)
        }
        _ => None,
    }
}

/// A pseudo-random generator (xorshift), so that failures can be repeated.
struct Random(u64);

impl Random {
    /// A number from 0 to n - 1.
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    /// A schema with at most `depth` levels of arrays and objects.
    fn schema(&mut self, depth: u32) -> Schema {
        match self.below(if depth == 0 { 4 } else { 8 }) {
            0 => Schema::Null,
            1 => Schema::Bool,
            2 => Schema::Number,
            3 => Schema::String,
            4 | 5 => Schema::Array(Box::new(self.schema(depth - 1)), self.below(3) as usize),
            _ => Schema::Object(
                (0..self.below(4))
                    .map(|i| (format!("k{i}"), self.schema(depth - 1)))
                    .collect(),
            ),
        }
    }

    /// A value that conforms to `schema`, sometimes with more elements or
    /// entries than the schema asks for.
    fn value(&mut self, schema: &Schema) -> Json {
        match schema {
            Schema::Null => Json::Null,
            Schema::Bool => Json::Bool(self.below(2) == 0),
            Schema::Number => Json::Number(self.below(1000) as f64 / 8.0),
            Schema::String => Json::String(format!("s{}", self.below(100))),
            Schema::Array(element, min) => {
                let length = *min as u64 + self.below(3);
                Json::Array((0..length).map(|_| self.value(element)).collect())
            }
            Schema::Object(required) => {
                let mut fields = BTreeMap::new();
                for (name, s) in required {
                    fields.insert(name.clone(), self.value(s));
                }
                if self.below(2) == 0 {
                    let s = self.schema(1);
                    fields.insert("extra".to_string(), self.value(&s));
                }
                Json::Object(fields)
            }
        }
    }

    /// An accessor that conforms to `schema`.
    fn accessor(&mut self, schema: &Schema) -> Accessor {
        if self.below(4) == 0 {
            return Accessor::End;
        }
        match schema {
            Schema::Object(fields) if !fields.is_empty() => {
                let i = self.below(fields.len() as u64) as usize;
                let (name, s) = fields.iter().nth(i).unwrap();
                Accessor::Field(name.clone(), Box::new(self.accessor(s)))
            }
            Schema::Array(element, min) => {
                let next = Box::new(self.accessor(element));
                if *min > 0 && self.below(2) == 0 {
                    Accessor::Index(self.below(*min as u64) as usize, next)
                } else {
                    Accessor::Map(next)
                }
            }
            _ => Accessor::End,
        }
    }

    /// Any accessor, which may or may not conform to a given schema.
    fn any_accessor(&mut self, depth: u32) -> Accessor {
        match self.below(if depth == 0 { 1 } else { 4 }) {
            0 => Accessor::End,
            1 => Accessor::Field(
                format!("k{}", self.below(3)),
                Box::new(self.any_accessor(depth - 1)),
            ),
            2 => Accessor::Index(
                self.below(3) as usize,
                Box::new(self.any_accessor(depth - 1)),
            ),
            _ => Accessor::Map(Box::new(self.any_accessor(depth - 1))),
        }
    }
}

/// The property of the exercise. If `a` does not conform to `s`, pipe must
/// return the error of check. Returns whether `a` conforms.
fn property(a: &Accessor, s: &Schema, v: Json) -> bool {
    assert!(conforms(&v, s), "bad generator: {v:?} : {s:?}");
    match check(a, s) {
        Ok(result_schema) => {
            let expected = evaluate(a, &v).expect("a conforming accessor applies");
            assert!(conforms(&expected, &result_schema), "{a:?} : {s:?}");
            assert_eq!(pipe(a, s, v), Ok(expected), "{a:?} : {s:?}");
            true
        }
        Err(error) => {
            assert_eq!(pipe(a, s, v), Err(error));
            false
        }
    }
}

#[test]
fn conforming_accessors() {
    let mut random = Random(14);
    for _ in 0..2_000 {
        let s = random.schema(4);
        let v = random.value(&s);
        let a = random.accessor(&s);
        assert!(property(&a, &s, v), "{a:?} : {s:?}");
    }
}

#[test]
fn arbitrary_accessors() {
    let mut random = Random(2026);
    let mut conforming = 0;
    let total = 2_000;
    for _ in 0..total {
        let s = random.schema(3);
        let v = random.value(&s);
        let a = random.any_accessor(3);
        conforming += u32::from(property(&a, &s, v));
    }
    // Both cases of the property were exercised.
    assert!(conforming > 100 && total - conforming > 100, "{conforming}");
}

fn nodes(value: &Json) -> usize {
    1 + match value {
        Json::Array(elements) => elements.iter().map(nodes).sum(),
        Json::Object(fields) => fields.values().map(nodes).sum(),
        _ => 0,
    }
}

#[test]
fn large_value() {
    let s = Schema::Array(
        Box::new(Schema::Object(
            [
                ("id".to_string(), Schema::Number),
                (
                    "tags".to_string(),
                    Schema::Array(Box::new(Schema::String), 2),
                ),
            ]
            .into(),
        )),
        100_000,
    );
    let mut random = Random(7);
    let v = random.value(&s);
    assert!(nodes(&v) > 400_000);

    let field = |name: &str, a| Accessor::Field(name.to_string(), Box::new(a));
    let end = || Accessor::End;
    for (a, conforming) in [
        (end(), true),
        (Accessor::Map(Box::new(field("id", end()))), true),
        (
            Accessor::Map(Box::new(field("tags", Accessor::Index(1, Box::new(end()))))),
            true,
        ),
        (Accessor::Index(0, Box::new(field("tags", end()))), true),
        (Accessor::Index(99_999, Box::new(end())), true),
        // These two do not conform.
        (Accessor::Index(100_000, Box::new(end())), false),
        (field("id", end()), false),
    ] {
        assert_eq!(property(&a, &s, v.clone()), conforming, "{a:?}");
    }
}
