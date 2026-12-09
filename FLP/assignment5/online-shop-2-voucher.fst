{- |
Session Types, Section 7.1 Example: Online Shopping. Part 2: a gift voucher

Fundamentals of Programming Languages
MSc in Informatics Engineering
Faculty of Sciences, University of Lisbon
2026/2027
Vasco T. Vasconcelos

Higher-order functions on channels. The mother does not give her son the
channel to the shop; she gives him a function, a gift voucher, that orders
exactly one book and completes the transaction.

Run with: freest online-shop-2-voucher.fst

The data, the protocols and the shop are those of online-shop-1-basic.fst.
-}

---------------------------------------------------------------------------
-- From Part 1: the data, the protocols and the shop
---------------------------------------------------------------------------

type Book = String
type Card = String
type Address = String

type Shop = &{ Add: ?Book ; Shop
             , Checkout: ?Card ; ?Address ; Wait
             }

type Shopper = +{ Add: !Book ; Shopper
                , Checkout: !Card ; !Address ; Close
                }

shop : Shop -> ()
shop (&Add s) =
  let (book, s) = receive s in
  putStrLn ("Shop: add " ++ book) ;
  shop s
shop (&Checkout s) =
  let (card, s) = receive s in
  let (address, s) = receive s in
  putStrLn ("Shop: checkout, card " ++ card ++ ", deliver to " ++ address) ;
  wait s

---------------------------------------------------------------------------
-- The voucher
---------------------------------------------------------------------------

-- The voucher has type Book -1-> Book: it takes the title chosen by the son
-- and returns the title actually ordered. The arrow is linear (-1->): the
-- voucher contains a channel to the shop, so it can be used only once

type Voucher = Book -1-> Book

-- The mother and the son talk on a channel of their own. The mother sends
-- the voucher and expects back the title of the book that was ordered

type Gift = !Voucher ; ?Book ; Close

-- The son uses the dual protocol

type Son = ?Voucher ; !Book ; Wait

-- Again, FreeST checks that the two protocols are dual

dualGift : Dual Gift -> Son
dualGift c = c

-- Which books are suitable for a child? The book leaves this open; we use a
-- short list of titles. In FreeST 5.0, == compares integers only, so we
-- compare strings character by character

eqString : String -> String -> Bool
eqString [] [] = True
eqString (c :: cs) (d :: ds) = ord c == ord d && eqString cs ds
eqString _ _ = False

isChildrensBook : Book -> Bool
isChildrensBook b =
  eqString b "Matilda" || eqString b "The Gruffalo" ||
  eqString b "Where the Wild Things Are"

-- mkVoucher builds the voucher. The type shows linearity at work: all arrows
-- are unrestricted up to the channel toShop, but the partial application
-- mkVoucher mBook card address toShop is a closure that contains the
-- channel, and so its type, Book -1-> Book, is linear.
--
-- The voucher orders the son's book if it is suitable, and the mother's
-- default book mBook otherwise.
--
-- The book says that the voucher "returns the title of the book that was
-- actually ordered", but its code returns sBook. We return the book that
-- was ordered.

mkVoucher : Book -> Card -> Address -> Shopper -> Book -1-> Book
mkVoucher mBook card address toShop sBook =
  let book = if isChildrensBook sBook then sBook else mBook in
  toShop |> select Add
         |> send book
         |> select Checkout
         |> send card
         |> send address
         |> close ;
  book

-- If we try to give mkVoucher an unrestricted type, FreeST complains:
--
-- mkVoucher : Book -> Card -> Address -> Shopper -> Book -> Book
--
--   Linear variable `toShop` of type `Shopper` ... is consumed in body of
--   an unrestricted function
--   (This would allow duplicating or discarding the value. Consider using a
--   linear function instead.)

---------------------------------------------------------------------------
-- The mother and the son
---------------------------------------------------------------------------

-- The mother no longer talks to the shop; she gives the son a voucher
-- built from her channel toShop. Note the last arrow: the partial
-- application mother book card address toShop contains the linear channel
-- toShop, hence its linear type Gift -1-> ()

mother : Book -> Card -> Address -> Shopper -> Gift -1-> ()
mother book card address toShop toSon =
  let (_, toSon) = toSon |> send (mkVoucher book card address toShop)
                         |> receive in
  close toSon

-- The son receives the voucher and applies it to his chosen book. The
-- interaction with the shop takes place when the voucher is applied. He
-- then sends the book actually ordered to the mother.
--
-- Because the voucher is linear, the son cannot apply it twice and order
-- two books:
--
--   let (voucher, toMother) = receive toMother in
--   let _ = voucher "Matilda" in
--   toMother |> send (voucher book) |> wait
--
--   Variable out of scope: `voucher`

son : Book -> Son -> ()
son book toMother =
  let (voucher, toMother) = receive toMother in
  toMother |> send (voucher book) |> wait

---------------------------------------------------------------------------
-- The system
---------------------------------------------------------------------------

-- Three threads (mother, son and shop) on two channels: one between the
-- mother and the shop, the other between the mother and the son.
--
-- channel @T returns a pair of endpoints of types T and Dual T. In the book,
-- new Shop yields (toShopper, toShop), of types Shop and Shopper, but new
-- Gift yields (toMother, toSon), where the son gets toMother, which should
-- then have type Son, not Gift. We create the channel at type Son, so that
-- toMother : Son and toSon : Dual Son, that is, Gift

system : Card -> Address -> Book -> Book -> ()
system mCard mAddress mBook sBook =
  let (toShopper, toShop) = channel @Shop in
  let (toMother, toSon) = channel @Son in
  fork (\_ -1-> mother mBook mCard mAddress toShop toSon) ;
  fork (\_ -1-> son sBook toMother) ;
  shop toShopper

-- The son chooses a children's book. Prints:
-- Shop: add The Gruffalo
-- Shop: checkout, card 1234-5678, deliver to Campo Grande, Lisboa

_ = system "1234-5678" "Campo Grande, Lisboa" "Matilda" "The Gruffalo"

-- The son chooses an unsuitable book; the mother's book is ordered. Prints:
-- Shop: add Matilda
-- Shop: checkout, card 1234-5678, deliver to Campo Grande, Lisboa

_ = system "1234-5678" "Campo Grande, Lisboa" "Matilda" "War and Peace"
