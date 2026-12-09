{- |
Session Types, Section 7.1 Example: Online Shopping. Part 3: serving on a
shared channel

Fundamentals of Programming Languages
MSc in Informatics Engineering
Faculty of Sciences, University of Lisbon
2026/2027
Vasco T. Vasconcelos

The shop of Parts 1 and 2 serves one client only. To serve several clients,
the shop offers a shared (unrestricted) channel, on which each client
obtains a fresh linear channel of type Shopper.

Run with: freest online-shop-3-server.fst

From the book to FreeST 5.0: the book's *!T, short for rec a . !T . a, is
written *!T in FreeST as well, and its dual is *?T. On these types, FreeST
uses send_ and receive_ rather than send and receive: send_ returns the
same shared endpoint, and receive_ returns only the value received.
-}

---------------------------------------------------------------------------
-- From Parts 1 and 2: the data, the protocols, the shop, the voucher, the
-- mother and the son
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

-- The shop, as in the book, without printing: from now on the shop runs in
-- threads forked by the server, and a FreeST program ends when its main
-- thread does, possibly before these threads print. Instead, the mother,
-- who runs in the main thread, prints the book that was ordered

shop : Shop -> ()
shop (&Add s) =
  let (_, s) = receive s in
  shop s
shop (&Checkout s) =
  let (_, s) = receive s in
  let (_, s) = receive s in
  wait s

type Voucher = Book -1-> Book
type Gift = !Voucher ; ?Book ; Close
type Son = ?Voucher ; !Book ; Wait

eqString : String -> String -> Bool
eqString [] [] = True
eqString (c :: cs) (d :: ds) = ord c == ord d && eqString cs ds
eqString _ _ = False

isChildrensBook : Book -> Bool
isChildrensBook b =
  eqString b "Matilda" || eqString b "The Gruffalo" ||
  eqString b "Where the Wild Things Are"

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

mother : Book -> Card -> Address -> Shopper -> Gift -1-> ()
mother book card address toShop toSon =
  let book = toSon |> send (mkVoucher book card address toShop)
                   |> receiveAndClose in
  putStrLn ("Mother: ordered " ++ book)

son : Book -> Son -> ()
son book toMother =
  let (voucher, toMother) = receive toMother in
  toMother |> send (voucher book) |> wait

---------------------------------------------------------------------------
-- The shop server
---------------------------------------------------------------------------

-- The server's endpoint: an unbounded series of outputs of Shopper
-- endpoints

type ShopServer = *!Shopper

-- The client's endpoint is the dual, an unbounded series of inputs

dualShopServer : Dual ShopServer -> *?Shopper
dualShopServer c = c

-- For each client, the server creates a channel, sends one endpoint (of
-- type Shopper) to the client, forks a thread that runs shop on the other
-- endpoint (of type Shop), and is ready to serve the next client.
--
-- The endpoint s is unrestricted: send_ returns it, and we pass it on to
-- the recursive call. We fork the shop before sending the endpoint to the
-- client; the book does it in the other order, which makes no difference

shopServer : ShopServer -> ()
shopServer s =
  let (local, remote) = channel @Shop in
  fork (\_ -1-> shop local) ;
  s |> send_ remote |> shopServer

-- FreeST 5.0 also offers the pair request/accept for session initiation
-- (see the Prelude); here we follow the book and send the endpoint
-- explicitly.

---------------------------------------------------------------------------
-- The mother as a client of the server
---------------------------------------------------------------------------

-- The mother receives a linear endpoint of type Shopper from the shared
-- endpoint toServer and proceeds as before.
--
-- In the book, receive yields a pair (toShop, toServer), where toServer,
-- being unrestricted, "can safely be discarded". In FreeST, receive_
-- returns only toShop; the endpoint toServer is still available, since it
-- is unrestricted.
--
-- Note the last arrow: the partial application
-- motherClient book card address toServer contains no linear values (the
-- shared endpoint toServer is unrestricted), and so its type, Gift -> (),
-- is unrestricted

motherClient : Book -> Card -> Address -> *?Shopper -> Gift -> ()
motherClient book card address toServer toSon =
  let toShop = receive_ toServer in
  mother book card address toShop toSon

---------------------------------------------------------------------------
-- The system
---------------------------------------------------------------------------

-- The system of Part 2, with ShopServer for Shop, and shopServer and
-- motherClient for shop and mother. As in the book:
--
-- system : Card -> Address -> Book -> Book -> ()
-- system mCard mAddress mBook sBook =
--   let (toClient, toServer) = channel @ShopServer in
--   let (toMother, toSon) = channel @Son in
--   fork (\_ -1-> motherClient mBook mCard mAddress toServer toSon) ;
--   fork (\_ -1-> son sBook toMother) ;
--   shopServer toClient
--
-- This program never terminates: the main thread runs the server, which
-- waits for clients forever. Below, we fork the server instead, and the
-- main thread runs the mother. A FreeST program ends when its main thread
-- does, so the server stops then.
--
-- (As in Part 2, the channel between mother and son is created at type
-- Son.)

system : Card -> Address -> Book -> Book -> ()
system mCard mAddress mBook sBook =
  let (toClient, toServer) = channel @ShopServer in
  let (toMother, toSon) = channel @Son in
  fork (\_ -1-> shopServer toClient) ;
  fork (\_ -1-> son sBook toMother) ;
  motherClient mBook mCard mAddress toServer toSon

-- Prints: Mother: ordered The Gruffalo

_ = system "1234-5678" "Campo Grande, Lisboa" "Matilda" "The Gruffalo"

-- A sustainable business: the same server for two families. The endpoint
-- toServer is unrestricted, so the main thread may use it twice

twoFamilies : ()
twoFamilies =
  let (toClient, toServer) = channel @ShopServer in
  fork (\_ -1-> shopServer toClient) ;
  let (toMother1, toSon1) = channel @Son in
  fork (\_ -1-> son "War and Peace" toMother1) ;
  motherClient "Matilda" "1234-5678" "Campo Grande, Lisboa" toServer toSon1 ;
  let (toMother2, toSon2) = channel @Son in
  fork (\_ -1-> son "Where the Wild Things Are" toMother2) ;
  motherClient "The Gruffalo" "8765-4321" "Rua da Escola Politécnica, Lisboa" toServer toSon2

-- Prints:
-- Mother: ordered Matilda
-- Mother: ordered Where the Wild Things Are

_ = twoFamilies
