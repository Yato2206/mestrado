/*---- configuration (every value can be overridden with spin -a -DNAME=value) ----*/

#ifndef SIMPLE
#define SIMPLE 1    /* 1: simple model;  0: model considering shutdown           */
#endif
#ifndef N
#define N 3         /* number of processes (the LTL formulas below are for N=3)  */
#endif
#ifndef BOUND
#define BOUND 1     /* overtaking bound tested by C4                              */
#endif
#ifndef MAXCRASH
#define MAXCRASH 1  /* shutdown model: maximum number of processes that may fail  */
#endif
#ifndef CRASHMASK
#define CRASHMASK 2047  /* shutdown model: bit k set = failure allowed at point k */
#endif
/* -DNOASSERT removes the assert in enter_cs(); use it for the liveness runs of
   the shutdown model (C1 fails there and the assert would stop the search).      */

/*---- aux defs ----*/

/* await (forall j in [lo,hi) | cond(s[j])): the registers are read one at a time,
   in increasing order of j; when a test fails the scan restarts (busy waiting)   */
inline await_forall_j(lo, hi, cond)
{
  do
  :: ok = true; j = lo;
     do
     :: j < hi -> if
                  :: cond -> j++
                  :: else -> ok = false; break
                  fi
     :: else -> break
     od;
     if
     :: ok -> break
     :: else -> skip
     fi
  od
}

/* one scan for: exists j != _pid | cond(s[j])      (result in 'found') */
inline exists_j_ne_pid(cond)
{
  found = false; j = 0;
  do
  :: j < N -> if
              :: j != _pid && cond -> found = true; break
              :: else -> j++
              fi
  :: else -> break
  od
}

/* await (exists j != _pid | cond(s[j])) */
inline await_exists_j_ne_pid(cond)
{
  do
  :: found = false; j = 0;
     do
     :: j < N -> if
                 :: j != _pid && cond -> found = true; break
                 :: else -> j++
                 fi
     :: else -> break
     od;
     if
     :: found -> break
     :: else -> skip
     fi
  od
}

/* prints the registers; only for use inside a d_step (it is the "MSC:" trace output) */
inline print_s()
{
  printf("s ="); k = 0;
  do
  :: k < N -> printf(" %d", s[k]); k++
  :: else -> break
  od;
  printf("\n"); k = 0
}

/*---- global vars ----*/

int s[N];             /* s[i] is written only by process i, initially 0.
                         int (not byte) so that a stray value such as 5 or -1 stays visible */

/*---- ghost vars (only observed by the properties, never read by the algorithm) ----*/

byte ncrit;           /* processes currently in their critical section                */
byte ntrying;         /* processes that wrote s=1 and have not entered (or failed)    */
bool inCS[N];         /* process is in its critical section                           */
bool trying[N];       /* process has expressed interest and has not yet entered       */
bool crashed[N];      /* process has failed (shutdown model only)                     */
byte ovt[N*N];        /* ovt[i*N+j] = entries by j since i expressed interest          */
bool bad;             /* some process was overtaken more than BOUND times by the same one */
byte ncrashed;        /* shutdown model: number of processes that have failed          */
bool crashInCS;       /* shutdown model, coverage: a process failed inside its CS      */
bool crashTrying;     /* shutdown model, coverage: a process failed while trying       */

inline enter_cs()
{
  d_step {
    trying[_pid] = false; ntrying--;
    inCS[_pid] = true;    ncrit++;
    k = 0;
    do
    :: k < N -> ovt[_pid*N+k] = 0;
                if
                :: k != _pid && trying[k] ->
                     ovt[k*N+_pid]++;
                     if
                     :: ovt[k*N+_pid] > BOUND ->
                          bad = true;
                          printf("MSC: P%d overtakes P%d for the %d-th time\n",
                                 _pid, k, ovt[k*N+_pid])
                     :: else -> skip
                     fi
                :: else -> skip
                fi;
                k++
    :: else -> break
    od;
    printf("MSC: P%d enters its critical section, ", _pid); print_s();
    k = 0                      /* dead local variable: reset it so that its leftover value
                                  does not multiply the number of states */
  };
#ifndef NOASSERT
  assert(ncrit == 1)
#endif
}

inline leave_cs()
{
  d_step { inCS[_pid] = false; ncrit--; printf("MSC: P%d leaves its critical section\n", _pid) }
}

#if SIMPLE

//////////////////////////////
// Simple Model of the Algorithm
//////////////////////////////

active [N] proctype P()
{
  byte j, k; bool ok, found;

  do                                                    /*  6: while true do */
  :: true ->
Remainder:
     /*  8 */ skip;

     /* 11 */ d_step { s[_pid] = 1; trying[_pid] = true; ntrying++;
                       printf("MSC: P%d wants to enter, ", _pid); print_s() };

     /* 14 */ await_forall_j(0, N, s[j] < 3);
     /* 15 */ s[_pid] = 3;
     /* 16 */ exists_j_ne_pid(s[j] == 1);
              if
     /* 17 */ :: found -> s[_pid] = 2;
     /* 18 */             await_exists_j_ne_pid(s[j] == 4)
              :: else  -> skip
     /* 19 */ fi;
     /* 20 */ s[_pid] = 4;
     /* 21 */ await_forall_j(0, _pid, s[j] < 2);

     /* 23 */ enter_cs();
CS:  /* 24 */ skip;                                    /* critical section */
     /* 26 */ leave_cs();

     /* 27 */ await_forall_j(_pid + 1, N, (s[j] < 2 || s[j] == 4));
     /* 28 */ s[_pid] = 0
  od                                                    /* 29: od */
}

#else

//////////////////////////////
// Model of the algorithm considering shutdown behaviour
//////////////////////////////

/* A process may fail at failure point 'id': its register becomes (and stays) 0 and it
   halts.  The failure is ONE atomic step, and the limit MAXCRASH is tested inside that
   same step (otherwise two processes could both pass the test and then fail).
   A failure in the middle of a read-only scan is equivalent to a failure at the
   preceding point, because a scan changes no shared variable.                        */
inline crash_point(id)
{
  if
  :: skip
  :: d_step {
       (ncrashed < MAXCRASH && ((CRASHMASK >> id) & 1));
       printf("MSC: P%d FAILS at failure point %d, ", _pid, id); print_s();
       if
       :: inCS[_pid]   -> crashInCS = true;   inCS[_pid] = false;   ncrit--
       :: else -> skip
       fi;
       if
       :: trying[_pid] -> crashTrying = true; trying[_pid] = false; ntrying--
       :: else -> skip
       fi;
       s[_pid] = 0; crashed[_pid] = true; ncrashed++
     };
     goto halted
  fi
}

active [N] proctype P()
{
  byte j, k; bool ok, found;

  do                                                    /*  6: while true do */
  :: true ->
     crash_point(0);
Remainder:
     /*  8 */ skip;

     /* 11 */ d_step { s[_pid] = 1; trying[_pid] = true; ntrying++;
                       printf("MSC: P%d wants to enter, ", _pid); print_s() };
     crash_point(1);

     /* 14 */ await_forall_j(0, N, s[j] < 3);
     crash_point(2);
     /* 15 */ s[_pid] = 3;
     crash_point(3);
     /* 16 */ exists_j_ne_pid(s[j] == 1);
              if
     /* 17 */ :: found -> s[_pid] = 2;
                          crash_point(4);
     /* 18 */             await_exists_j_ne_pid(s[j] == 4)
              :: else  -> skip
     /* 19 */ fi;
     crash_point(5);
     /* 20 */ s[_pid] = 4;
     crash_point(6);
     /* 21 */ await_forall_j(0, _pid, s[j] < 2);
     crash_point(7);

     /* 23 */ enter_cs();
CS:  /* 24 */ skip;                                    /* critical section */
     crash_point(8);                                    /* failure inside the CS */
     /* 26 */ leave_cs();

     crash_point(9);
     /* 27 */ await_forall_j(_pid + 1, N, (s[j] < 2 || s[j] == 4));
     crash_point(10);
     /* 28 */ s[_pid] = 0
  od;                                                   /* 29: od */
halted:
  skip                                                  /* halted: s[_pid] stays 0 forever */
}

#endif

//////////////////////////////
// LTL properties (the same formulas serve both models; in the simple model
// nobody fails, so the 'crashed' disjuncts are simply false)
//////////////////////////////

#define inrange(x)  (s[x] >= 0 && s[x] <= 4)
ltl range_inv    { [] (inrange(0) && inrange(1) && inrange(2)) }

/* C1, two ways (as in class): ghost counter, and labels with remote references */
ltl c1_mutex     { [] (ncrit <= 1) }
ltl c1_mutex_lbl { [] (!(P[0]@CS && P[1]@CS) && !(P[0]@CS && P[2]@CS) && !(P[1]@CS && P[2]@CS)) }

/* C2: whenever somebody is trying, someone eventually enters, or nobody is trying
       any more (in the shutdown model: everybody who was trying has failed)       */
ltl c2_nodeadlk  { [] ((ntrying > 0) -> <> (ncrit > 0 || ntrying == 0)) }

/* C3: a process that expresses interest eventually enters (unless it fails) */
ltl c3_starv0    { [] (trying[0] -> <> (inCS[0] || crashed[0])) }
ltl c3_starv1    { [] (trying[1] -> <> (inCS[1] || crashed[1])) }
ltl c3_starv2    { [] (trying[2] -> <> (inCS[2] || crashed[2])) }

/* Weak versus strong fairness.  SPIN's -f option gives WEAK fairness.  Strong fairness
   can be encoded in the formula as in class:
     #define SFAIR(k) (([]<> enabled(k)) -> ([]<> (_last == k)))
   and the property checked as  (SFAIR(0) && SFAIR(1) && SFAIR(2)) -> <property>, without -f.
   It is NOT included here: with three premises SPIN's LTL translator did not finish
   (spin -a ran for more than a minute).  It would also add nothing: every wait of the
   model is a busy-wait loop, so a process that has not halted is ALWAYS enabled, and
   then "enabled infinitely often" and "enabled continuously" coincide, i.e. strong and
   weak fairness are the same assumption.  So what holds under -f holds under strong
   fairness too.                                                                        */

/* C4: nobody is overtaken more than BOUND times by the same process */
ltl c4_overtake  { [] !bad }

#if !SIMPLE
/* coverage checks for the shutdown model: these MUST be violated, which shows that
   failures inside the critical section / while trying are really reachable        */
ltl cov_crash_cs  { [] !crashInCS }
ltl cov_crash_try { [] !crashTrying }
#endif

/*
*****************************************************************************
 VERIFICATION  (commands, results, conclusions; N=3; SPIN 6.5.2, 64-bit)
*****************************************************************************
 Replace "spin -a" by "spin -a -DSIMPLE=0" for the shutdown model (and add
 -DNOASSERT when the property is not C1, see the top of the file).
 Add -DBOUND=2 to test the overtaking bound 2 instead of 1.

--- 1. Plain run: assertion in enter_cs() (mutual exclusion) + invalid end states
      spin -a teste_1_improved.pml
      gcc -O2 -DNOCLAIM -DCOLLAPSE -o pan pan.c
      ./pan -m2000000
  Simple model:   errors: 0  (811434 states)
  Conclusion: the assert never fails, so two processes are never in the critical
  section together (C1).  The processes never block (the waits are loops), so
  "invalid end states" says nothing about deadlock here; C2 needs LTL (3 below).

--- 2. Safety properties (never claims; compile with -DSAFETY)
      gcc -O2 -DSAFETY -DCOLLAPSE -o pan pan.c
      ./pan -m2000000 -N range_inv      (register always in [0..4])
      ./pan -m2000000 -N c1_mutex       (C1 with the ghost counter)
      ./pan -m2000000 -N c1_mutex_lbl   (C1 with labels, P[0]@CS ..., as in class)
      ./pan -m2000000 -N c4_overtake    (C4)
  Simple model:   range_inv, c1_mutex, c1_mutex_lbl: errors: 0 (811434 states)
                  c4_overtake, BOUND=1: errors: 1;  BOUND=2: errors: 0 (432377 states)
  Conclusions: the registers stay in [0..4] and C1 holds, checked in three
  independent ways.  C4 is violated: a process can be overtaken twice.  Replay:
      ./pan -i -m2000000 -N c4_overtake     (shortest counterexample)
      ./pan -r -S -N c4_overtake            (prints only the "MSC:" lines)
  The overtaking bound that does hold is 2.

--- 3. Liveness properties (acceptance cycles; NO -DSAFETY, NO -DBFS)
      gcc -O2 -DNFAIR=5 -DCOLLAPSE -o pan pan.c
      ./pan -a -m2000000 -N c2_nodeadlk                 (no fairness)
      ./pan -a -f -m2000000 -w26 -N c2_nodeadlk         (weak fairness)
      (same for c3_starv0, c3_starv1, c3_starv2)
  Simple model:   no fairness:    errors: 1 for C2 and for C3 of P0, P1 and P2
                  weak fairness:  errors: 0 for all four (about 1.6M states each)
  Conclusions: without fairness a scheduler that never runs some process gives a
  counterexample cycle.  Under weak fairness there is no counterexample, so
  C2 and C3 hold, and weak fairness is enough (see the note on strong fairness
  next to the properties).

--- 4. C5, shutdown safety (SIMPLE=0, MAXCRASH=1: one process may fail anywhere)
  Coverage:   cov_crash_cs, cov_crash_try: errors: 1 (as required: the failures
              inside the critical section and while trying are reachable).
  Safety:     range_inv: errors: 0 (3480614 states)
              c1_mutex, c1_mutex_lbl: errors: 1       c4_overtake, BOUND=2: errors: 0
  Liveness:   c2_nodeadlk, c3_starv0, c3_starv1, c3_starv2, weak fairness: errors: 1
  Localisation (-DCRASHMASK=<1 << point>, one failure point at a time):
              C1 fails only for points 6, 7, 8, 9 (the register is 4, so the exit
              handshake of line 27 is skipped);  C2 fails for points 1, 2, 3, 5, 6, 7,
              8, 9 (a process at state 2 waits for a 4 that never comes);  points 0,
              4 and 10 are harmless.
  Counterexample in readable form:
      ./pan -i -m2000000 -N c1_mutex ; ./pan -r -S -N c1_mutex
  Conclusion: the algorithm is NOT immune to shutdown failures: with three
  processes and one failure, C1, C2 and C3 are violated (C5 does not hold).
  What survives: the register range and the overtaking bound 2.
*/
