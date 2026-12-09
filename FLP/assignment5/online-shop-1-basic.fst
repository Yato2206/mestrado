{- |
Session Types, Section 7.1 Example: Online Shopping. Part 1: a shop and a
shopper

Fundamentals of Programming Languages
MSc in Informatics Engineering
Faculty of Sciences, University of Lisbon
2026/2027
Vasco T. Vasconcelos

The examples of Section 7.1 in FreeST, in four files, following the order of
the book:

  online-shop-1-basic.fst      the shop, the mother and a first system
  online-shop-2-voucher.fst    a gift voucher: sending functions on channels
  online-shop-3-server.fst     serving on a shared channel
  online-shop-4-subtyping.fst  removing and adding options

Run with: freest online-shop-1-basic.fst

From the book to FreeST 5.0:

  book                              FreeST
  ----                              ------
  end?  /  end!                     Wait  /  Close
  ?T.S  /  !T.S                     ?T ; S  /  !T ; S
  &{add: S, ...}  /  ⊕{add: S, ...}  &{Add: S, ...}  /  +{Add: S, ...}
  T →ω U  /  T →1 U                 T -> U  /  T -1-> U
  T ⊗1 U                            (T, U)
  unit                              ()
  new S                             channel @S
  fork (λ_. e)                      fork (\_ -1-> e)
  match s with {add s → e, ...}     case s of &Add s -> e ...

Labels in FreeST start with an upper-case letter. A definition must come
before the definitions that use it.
-}
type IntStream : 1S = +{Done: Close, More: !Int ; IntStream}
---------------------------------------------------------------------------
-- The data
---------------------------------------------------------------------------

-- The book assumes "suitable datatypes" for the title of a book, the payment
-- card details and the delivery address. Strings will do

type Book = String
type Card = String
type Address = String

---------------------------------------------------------------------------
-- The protocols
---------------------------------------------------------------------------

-- The shop offers two options (an external choice, &): Add a book and keep
-- shopping, or Checkout, receiving the card details and the address. Then
-- it waits for the client to close the channel

type Shop = &{ Add: ?Book ; Shop
             , Checkout: ?Card ; ?Address ; Wait
             }

-- The shopper chooses (an internal choice, +) a series of books, then
-- checks out, sending the card details and the address, and closes the
-- channel

type Shopper = +{ Add: !Book ; Shopper
                , Checkout: !Card ; !Address ; Close
                }

-- "It should be easy to see that these two protocols are dual to one
-- another." FreeST can check it for us: the identity function below
-- type-checks only because Dual Shop and Shopper are equivalent types

dualShop : Dual Shop -> Shopper
dualShop c = c

---------------------------------------------------------------------------
-- The mother
---------------------------------------------------------------------------

-- The mother buys one book and checks out. Each operation consumes the
-- channel endpoint and returns it with a new type: after select Add,
-- toShop has type !Book ; Shopper; after send book, type Shopper again. We
-- rebind the name toShop with let, as in the book; each toShop is a fresh
-- variable.
--
-- All arrows are unrestricted (->): Book, Card and Address are unrestricted
-- types, so the partial applications of mother can be shared

mother : Book -> Card -> Address -> Shopper -> ()
mother book card address toShop =
  let toShop = select Add toShop in
  let toShop = send book toShop in
  let toShop = select Checkout toShop in
  let toShop = send card toShop in
  let toShop = send address toShop in
  close toShop

-- The same function in the usual FreeST style: the reverse application
-- operator |> threads the channel from one operation to the next, so that
-- we do not have to name each intermediate endpoint

mother' : Book -> Card -> Address -> Shopper -> ()
mother' book card address toShop =
  toShop |> select Add
         |> send book
         |> select Checkout
         |> send card
         |> send address
         |> close

-- Linearity at work: a function that tries to use the endpoint twice is
-- rejected
--
-- greedyMother : Book -> Shopper -> ()
-- greedyMother book toShop =
--   let toShop1 = toShop |> select Add |> send book in
--   toShop |> select Checkout |> send "card" |> send "address" |> close
--
--   Variable out of scope: `toShop`
--
-- (the first line consumes toShop, which is no longer in scope at the
-- second)

---------------------------------------------------------------------------
-- The shop
---------------------------------------------------------------------------

-- The shop is recursive, to handle a series of Add. The case expression
-- (match, in the book) receives a label and continues with the channel at
-- the type of the corresponding option. The book does not show how the
-- order is stored or delivered; we print it

shop : Shop -> ()
shop s =
  case s of
    &Add s ->
      let (book, s) = receive s in
      putStrLn ("Shop: add " ++ book) ;
      shop s
    &Checkout s ->
      let (card, s) = receive s in
      let (address, s) = receive s in
      putStrLn ("Shop: checkout, card " ++ card ++ ", deliver to " ++ address) ;
      wait s

-- The same function in the usual FreeST style: one equation per option,
-- with patterns &Add s and &Checkout s on the channel. Each equation
-- receives the label and binds s to the continuation of the channel, as the
-- branches of case do

shop' : Shop -> ()
shop' (&Add s) =
  let (book, s) = receive s in
  putStrLn ("Shop: add " ++ book) ;
  shop' s
shop' (&Checkout s) =
  let (card, s) = receive s in
  let (address, s) = receive s in
  putStrLn ("Shop: checkout, card " ++ card ++ ", deliver to " ++ address) ;
  wait s

---------------------------------------------------------------------------
-- A first system
---------------------------------------------------------------------------

-- channel @Shop creates the two endpoints of a channel, of types Shop and
-- Dual Shop (that is, Shopper). The mother runs in a new thread; the shop
-- runs in the main thread. (The book's system, in Part 2, also involves
-- the son.)

system : Book -> Card -> Address -> ()
system book card address =
  let (toShopper, toShop) = channel @Shop in
  fork (\_ -1-> mother book card address toShop) ;
  shop toShopper

-- Prints:
-- Shop: add Matilda
-- Shop: checkout, card 1234-5678, deliver to Campo Grande, Lisboa

_ = system "Matilda" "1234-5678" "Campo Grande, Lisboa"

-- The same system with the second versions, mother' and shop'. Prints:
-- Shop: add The Gruffalo
-- Shop: checkout, card 8765-4321, deliver to Rua da Escola Politécnica, Lisboa

system' : Book -> Card -> Address -> ()
system' book card address =
  let (toShopper, toShop) = channel @Shop in
  fork (\_ -1-> mother' book card address toShop) ;
  shop' toShopper

_ = system' "The Gruffalo" "8765-4321" "Rua da Escola Politécnica, Lisboa"
