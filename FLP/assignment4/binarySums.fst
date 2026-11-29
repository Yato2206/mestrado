-- 1

-- ∀X. (T -> X) -> (U -> X) -> X
-- X = c, T = a, U = b
type Sum a b = forall (c:*T) -> (a -> c) -> (b -> c) -> c

-- ∀X1. ∀X2. X1 -> X1 + X2
inl : forall (a:*T) (b:*T) -> a -> Sum a b
-- inl := lambda X1 . (lambda X2 . (lambda x : X1 . (lambda X . (lambda x1 : (X1 -> X) . (lambda x2 : (X2 -> X) . (x1 x))))))
-- X1 = a, X2 = b, X = c, x = x, x1 = f, x2 = g
inl @a @b x = \@(c:*T) (f:a -> c) (g:b -> c) -> f x

-- ∀X1. ∀X2. X2 -> X1 + X2
inr : forall (a:*T) (b:*T) -> b -> Sum a b
-- inr := lambda X1 . (lambda X2 . (lambda x : X2 . (lambda X . (lambda x1 : (X1 -> X) . (lambda x2 : (X2 -> X) . (x2 x))))))
-- X1 = a, X2 = b, X = c, x = y, x1 = f, x2 = g
inr @a @b y = \@(c:*T) (f:a -> c) (g:b -> c) -> g y

-- ∀X1. ∀X2. ∀X3. X1 + X2 -> (X1 -> X3) -> (X2 -> X3) -> X3
cases : forall (a:*T) (b:*T) (c:*T) -> Sum a b -> (a -> c) -> (b -> c) -> c
--cases :=  lambda X1 . (lambda X2 . (lambda X3 . (lambda x : (X1 sum X2) . (lambda x1 : (X1 -> X3) . (lambda x2 : (X2 -> X3) . (((x {X3}) x1) x2)))))
-- X1 = a, X2 = b, X3 = c, x = s, x1 = f, x2 = g
cases @a @b @c s f g = s @c f g

-- 2

-- ∀X1. ∀X2. (X1 -> String) -> (X2 -> String) -> (X1 + X2) -> String
-- X1 = a, X2 = b
showSumVal : forall (a:*T) (b:*T) -> (a -> String) -> (b -> String) -> Sum a b -> String
-- showSumVal := ΛX1. ΛX2. λshowA : X1 -> String. λshowB : X2 -> String. λs : X1 + X2.
showSumVal @a @b showA showB s = cases @a @b @String s (\(x:a) -> "inl " ++ showA x) (\(y:b) -> "inr " ++ showB y)

-- 3
five : Sum Int Bool
five = inl @Int @Bool 5

-- Tests
_= print ("=============TEST EXERCISE 3==============")
_= putStrLn (showSumVal @Int @Bool show show five) -- expected: inl 5

-- 4
-- ∀X1. ∀X2. X1 + X2 -> X1 -> X1
fromL : forall (a:*T) (b:*T) -> Sum a b -> a -> a
-- fromL := ΛX1. ΛX2. λs : X1 + X2. λd : X1. cases [X1] [X2] [X1] s (λx : X1. x) (λy : X2. d)
-- X1 = a, X2 = b, s = s, d = d, x = x, y = y
fromL @a @b s d = cases @a @b @a s (\(x:a) -> x) (\(y:b) -> d)
-- 5
v5: Sum Int Bool
v5 = inl 435

-- Tests
_= print ("=============TEST EXERCISE 5==============")
_= print (fromL v5 0) -- expected: 435 (inl)

-- 6
v6: Sum Int Bool
v6 = inr True

-- Tests
_= print ("=============TEST EXERCISE 6==============")
_= print (fromL v6 0) -- expected: 0 (default inr)