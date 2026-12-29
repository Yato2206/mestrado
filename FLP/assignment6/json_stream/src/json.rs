// exercise 6

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// NaN and the infinities are not JSON numbers.
    Number(f64),
    String(String),
    Array(Vec<Json>),
    /// Keys are pairwise distinct and their order is irrelevant.
    Object(BTreeMap<String, Json>),
}