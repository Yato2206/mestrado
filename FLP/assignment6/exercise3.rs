#[derive(Clone)]
struct Person { name: String, age: u32 }

fn main() {
    let p = Person { name: String::from("Al"), age: 9 };
    let a = p.age;
    let n = &p.name;
    println!("{a} {n}");
    let q = p;
    println!("{}", q.age);
}