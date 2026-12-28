use std::sync::mpsc;
use std::thread;

fn main() {

    let (sender, receiver) = mpsc::channel::<i32>();
    /*thread::spawn(move || {
        let n = 41;
        if n > 100 { sender.send(n).unwrap() }
    });*/
    thread::spawn(move || {
        std::mem::forget(sender);
    });
    println!("{:?}", receiver.recv());
}