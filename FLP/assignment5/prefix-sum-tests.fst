type Scan = !Int ; ?Int ; ![Int] ; Close

size : [Int] -> Int
size []        = 0
size (_ :: xs) = 1 + size xs
 
-- half n = n / 2, without division
half : Int -> Int
half n = if n < 2 then 0 else 1 + half (n - 2)
 
append : [Int] -> [Int] -> [Int]
append []        ys = ys
append (x :: xs) ys = x :: append xs ys

-- 1
scan : [Int] -> Scan -> ()
-- leaf: a list with one integer
scan (x :: []) c =
  let c      = send x c in            -- up: the sum of the list
  let (o, c) = receive c in           -- down: the offset from the parent
  let c      = send [o + x] c in      -- collection: the prefix sum
  close c
-- internal node: a list with two or more integers
scan xs c =
  let n = half (size xs) in
  let (l, r) = splitAt n xs in
  -- one channel per child: the child gets the Scan endpoint
  let (cl, pl) = channel @Scan in
  let (cr, pr) = channel @Scan in
  fork (\_ -1-> scan l cl) ;
  fork (\_ -1-> scan r cr) ;
  -- up: the sums of the children, and the sum of this list to the parent
  let (sl, pl) = receive pl in
  let (sr, pr) = receive pr in
  let c        = send (sl + sr) c in
  -- down: the offset from the parent, and the offsets to BOTH children
  -- before waiting for any prefix sums, so that the two subtrees run their
  -- down phase in parallel
  let (o, c) = receive c in
  let pl     = send o pl in
  let pr     = send (o + sl) pr in
  -- collection: the prefix sums of the children, concatenated to the parent
  let (ql, pl) = receive pl in
  let (qr, pr) = receive pr in
  wait pl ;
  wait pr ;
  let c = send (append ql qr) c in
  close c

-- 10

prefixSums : [Int] -> [Int]
prefixSums [] = []
prefixSums xs =
  let p      = forkWith @(Dual Scan) (scan xs) in
  let (_, p) = receive p in
  let p      = send 0 p in
  let (r, p) = receive p in
  wait p ;
  r

-- testes

-- [3, -1, 4, 1, 5] gives [3, 2, 6, 7, 12]
_ = print ("==================================================== 9 and 10 ====================================================")
_ = putStrLn (show (prefixSums [3, 0 - 1, 4, 1, 5]))
 
_ = putStrLn (show (prefixSums [])) -- []

-- 11
_= print ("==================================================== 11 ====================================================")
-- Sequential prefix sums, with an accumulator
seqFrom : Int -> [Int] -> [Int]
seqFrom _   []        = []
seqFrom acc (x :: xs) = (acc + x) :: seqFrom (acc + x) xs
 
seqSums : [Int] -> [Int]
seqSums xs = seqFrom 0 xs
 
-- Equality of lists of integers (== compares integers only)
eqList : [Int] -> [Int] -> Bool
eqList []        []        = True
eqList (x :: xs) (y :: ys) = x == y && eqList xs ys
eqList _         _         = False
 
-- Test inputs: [f 1, ..., f n], with f i = i*i - 10*i, so that there are
-- negative, zero and positive elements
inputFrom : Int -> Int -> [Int]
inputFrom i n =
  if i > n then [] else (i * i - 10 * i) :: inputFrom (i + 1) n
 
input : Int -> [Int]
input n = inputFrom 1 n
 
showRest : [Int] -> String
showRest []        = "]"
showRest (x :: xs) = "," ++ show x ++ showRest xs
 
-- Show a list of integers (so that we do not depend on show for lists)
showList : [Int] -> String
showList []        = "[]"
showList (x :: xs) = "[" ++ show x ++ showRest xs 

lastOf : [Int] -> Int
lastOf []        = 0
lastOf (x :: []) = x
lastOf (_ :: xs) = lastOf xs
 
verdict : Bool -> String
verdict ok = if ok then "ok" else "FAIL"
 
-- Run one test, printing everything that is compared:
--   input, parallel result, sequential result, verdict
test : Int -> ()
test n =
  let xs  = input n in
  let par = prefixSums xs in
  let sq  = seqSums xs in
  putStrLn ("length " ++ show n) ;
  putStrLn ("  input:      " ++ showList xs) ;
  putStrLn ("  parallel:   " ++ showList par) ;
  putStrLn ("  sequential: " ++ showList sq) ;
  putStrLn ("  " ++ verdict (eqList par sq))
 
-- For long lists, print only the length, the last prefix sum (the sum of
-- the whole list) of each version, and the verdict on the whole lists
testBig : Int -> ()
testBig n =
  let xs  = input n in
  let par = prefixSums xs in
  let sq  = seqSums xs in
  putStrLn ("length " ++ show n ++ ": last parallel " ++ show (lastOf par)
            ++ ", last sequential " ++ show (lastOf sq)
            ++ ", " ++ verdict (eqList par sq))
 
-- Lengths i to n
testFrom : Int -> Int -> ()
testFrom i n =
  if i > n then () else (test i ; testFrom (i + 1) n)
 
-- The example of the exercise: [3, -1, 4, 1, 5] gives [3, 2, 6, 7, 12]
example : [Int]
example = [3, 0 - 1, 4, 1, 5]
 
_ = putStrLn ("example:  " ++ showList (prefixSums example))
_ = putStrLn ("expected: [3,2,6,7,12]")
 
-- Lengths 0 to 20 (powers of two and not), around 32, and a long list
_ = testFrom 0 20
_ = test 31
_ = test 32
_ = test 33
_ = testBig 100

-- 12
