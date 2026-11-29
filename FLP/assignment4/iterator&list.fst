-- 7

-- ∀X. X -> (X -> X) -> X
-- X = c
type Nat = forall (c:*T) -> c -> (c -> c) -> c

zero : Nat
-- zero := ΛX. λz : X. λs : X -> X. z
-- X = c, z = z, s = s
zero @c z s = z

succ' : Nat -> Nat
-- succ' := λn : Nat. ΛX. λz : X. λs : X -> X. s (n [X] z s)
-- X = c, n = n, z = z, s = s
succ' n = \@(c:*T) (z:c) (s:c -> c) -> s (n @c z s)

-- 8

-- ∀X. Nat -> X -> (X -> X) -> X
iter : forall (c:*T) -> Nat -> c -> (c -> c) -> c
-- iter := ΛX. λn : Nat. λz : X. λs : X -> X. n [X] z s
-- X = c, n = n, z = z, s = s
iter @c n z s = n @c z s
 
 -- 9

-- plus := λm : Nat. λn: Nat. iter [Nat] m n succ
plus : Nat -> Nat -> Nat
-- plus := λm : Nat. λn : Nat. iter [Nat] m n succ'
-- m = m, n = n
plus m n = iter @Nat m n succ'

-- 10 

toInt : Nat -> Int
-- toInt := λn : Nat. iter [Int] n 0 (λk : Int. k + 1)
-- n = n, k = k
toInt n = iter @Int n 0 (\(k:Int) -> k + 1)

-- 11

one : Nat
one = succ' zero

two : Nat
two = succ' one

three : Nat
three = succ' two

-- Tests
_= print "=============TESTS EXERCISE 11=============="
_= print (toInt (plus one two))  -- expected: 3
_= print (toInt three)           -- expected: 3

{-
    Resultado obtido de plus one two: 3, igual a three. 
    O plus one two da secção 2 deu o seguinte valor: ΛX. λx1 : (X -> X). λx2 : X. x1 (((two [X]) x1) x2), que é diferente de 3, como provado nesse
exercício (15). Como explicado antes, a avaliação é call-by-value e não reduz debaixo de lambda,
por isso esse redex (((two [X]) x1) x2) nunca é reduzido.
    Aqui, toInt aplica cada numeral para um tipo, base case e step. Os lambdas são aplicados e o redex é reduzido.
    No final, ambos os resultados são 3, contudo os termos obtidos são diferentes, à semelhança do exercício 15 da secção 2.
-}

-- 12

times : Nat -> Nat -> Nat
-- times := λm : Nat. λn : Nat. iter [Nat] m zero (plus n)
-- m = m, n = n
times m n = iter @Nat m zero (plus n)

-- Tests
_= print "=============TESTS EXERCISE 12=============="
_= print (toInt (times two three))               -- expected: 6

-- 13

-- Tapl definition of List X = ∀R. (X -> R -> R) -> R -> R
-- X = a, R = r
type List a = forall (r:*T) -> r -> (a -> r -> r) -> r

-- 14

-- nil : ∀X. List X
nil : forall (a:*T) -> List a
-- nil := ΛX. ΛR. λz : R. λs : X -> R -> R. z
-- X = a, R = r, z = z, s = s
nil @a @r z s = z

-- cons : ∀X. X -> List X -> List X
cons : forall (a:*T) -> a -> List a -> List a
-- cons := ΛX. λx : X. λxs : List X. ΛR. λz : R. λs : X -> R -> R. s x (xs [R] z s)
-- X = a, R = r, x = x, xs = xs, z = z, s = s
cons @a x xs = \@(r:*T) (z:r) (s:a -> r -> r) -> s x (xs @r z s)

-- 15

-- ∀X. List X -> Bool
null' : forall (a:*T) -> List a -> Bool
-- null' := ΛX. λl : List X. l [Bool] true (λx : X. λacc : Bool. false)
-- X = a, l = l, x = x, acc = acc
null' @a l = l @Bool True (\(x:a) (acc:Bool) -> False)
 
-- 16

aNatList : List Nat
-- aNatList := [0, 1, 2, 4]
aNatList = cons @Nat zero (cons @Nat one (cons @Nat two (cons @Nat (succ' three) (nil @Nat))))

-- 17

-- ∀X. List X -> Nat
length : forall (a:*T) -> List a -> Nat
-- length := ΛX. λl : List X. l [Nat] zero (λx : X. λacc : Nat. succ' acc)
-- X = a, l = l, x = x, acc = acc
length @a l = l @Nat zero (\(x:a) (acc:Nat) -> succ' acc)

-- Tests
_ = print "=============TESTS EXERCISE 17=============="
_ = print (toInt (length @Nat aNatList))                      -- expected: 4

-- 18

sumNats : List Nat -> Nat
-- sumNats := λl : List Nat. l [Nat] zero plus
sumNats l = l @Nat zero plus

-- Tests
_ = print "=============TESTS EXERCISE 18=============="
_ = print (toInt (sumNats aNatList))                     -- expected: 7

-- 19

-- ∀X. Nat -> X -> List X
replicate : forall (a:*T) -> Nat -> a -> List a
-- replicate := ΛX. λn : Nat. λv : X. iter [List X] n (nil [X]) (cons [X] v)
-- X = a, n = n, v = v
replicate @a n v = iter @(List a) n (nil @a) (cons @a v)

four : Nat
four = succ' three

-- Tests
_ = print "=============TESTS EXERCISE 19=============="
_ = print (toInt (length @Char (replicate @Char four 'a')))  -- expected: 4
