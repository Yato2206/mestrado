fn consume(s: String) -> usize { s.len() }
/*
fn f(b: bool) -> usize {
    let s = String::from("hello");
    let n = if b { consume(s) } else { 0 };
    n
}
*/

fn f(b: bool) -> usize {
    let s = String::from("hello");
    let n = if b {
        consume(s)
    } else {
        drop(s);
        0
    };
    n
}
/*
fn g(b: bool) -> usize {
    let s = String::from("hello");
    let n = if b { consume(s) } else { 0 };
    n + s.len()
}*/

fn main() {
    //let mut s = String::from("a");
    let s = String::from("a");
    let t = s;
    let s2 = String::from("b");
    println!("{s2} {t}");
}