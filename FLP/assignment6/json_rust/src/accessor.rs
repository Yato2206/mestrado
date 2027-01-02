// exercise 9

// a ::= .s a | [n] a | map a | end
 
// The whole grammar is defined, although main only builds some of it.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Accessor {
    /// `.s a`: applies `a` to the entry of an object labelled `s`.
    Field(String, Box<Accessor>),
    /// `[n] a`: applies `a` to the n-th entry (0-based) of an array.
    Index(usize, Box<Accessor>),
    /// `map a`: applies `a` to each element of an array.
    Map(Box<Accessor>),
    /// `end`: returns the value unchanged.
    End,
}
 
#[cfg(test)]
mod tests {
    use super::Accessor::*;
 
    /// The two examples of the assignment can be written.
    #[test]
    fn assignment_accessors() {
        // ."socialProfiles" [0] end
        let first = Field(
            "socialProfiles".to_string(),
            Box::new(Index(0, Box::new(End))),
        );
        // ."socialProfiles" map ."name" end
        let names = Field(
            "socialProfiles".to_string(),
            Box::new(Map(Box::new(Field("name".to_string(), Box::new(End))))),
        );
        assert_ne!(first, names);
    }
}