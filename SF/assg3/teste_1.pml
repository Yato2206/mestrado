#define SIMPLE 1  /* Set SIMPLE to 1 for the simple model                  */
                  /* Set SIMPLE to 0 for the model considering shutdown.   */

#define  N  3

/* ---------- other required definitions ---------- */

/* await (forall j in [lo,hi) | cond(s[j])): registers read one at a time,
   in increasing order; restart the scan if a test fails (busy waiting)   */
inline await_forall(lo, hi, cond)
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

/* one scan for: exists j != _pid | cond(s[j])  (result in 'found') */
inline exists_other(cond)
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
inline await_exists_other(cond)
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

/* ghost variables (shared by both models) */
byte ncrit = 0;          /* number of processes in the critical section      */
bool inCS[N];            /* process i is in its critical section             */
bool trying[N];          /* i has expressed interest and has not yet entered */
byte ovt[N*N];   /* ovt[i*N+j] = entries by j since i expressed interest */
bool bad = false;
bool crashed[N];         /* only used by the shutdown model                  */


inline enter_cs()
{
  d_step {
    trying[_pid] = false; inCS[_pid] = true;
    k = 0;
    do
    :: k < N -> ovt[_pid*N+k] = 0;
                if
                :: k != _pid && trying[k] ->
                     ovt[k*N+_pid]++;
                     if
                     :: ovt[k*N+_pid] > 1 -> bad = true
                     :: else -> skip
                     fi
                :: else -> skip
                fi;
                k++
    :: else -> break
    od;
    ncrit++
  };
  assert(ncrit == 1)
}

inline leave_cs()
{
  d_step { inCS[_pid] = false; ncrit-- }
}

#if SIMPLE

//////////////////////////////
// Simple Model of the Algorithm
//////////////////////////////

int s[N];      /* instead of byte s[N]: a stray value such as 5 or -1 stays visible */          

active [N] proctype P()
{
  byte j, k; bool ok, found;

  do
  :: true ->
     /* remainder */
     skip;

     /* expressing interest */
     d_step { s[_pid] = 1; trying[_pid] = true };

     /* waiting */
     await_forall(0, N, s[j] < 3);
     s[_pid] = 3;
     exists_other(s[j] == 1);
     if
     :: found -> s[_pid] = 2;
                 await_exists_other(s[j] == 4)
     :: else  -> skip
     fi;
     s[_pid] = 4;
     await_forall(0, _pid, s[j] < 2);

     /* entering */
     enter_cs();
     /* critical section */
     skip;

     /* exiting */
     leave_cs();
     await_forall(_pid + 1, N, (s[j] < 2 || s[j] == 4));
     s[_pid] = 0
  od
}

#define inrange(i)  (s[i] >= 0 && s[i] <= 4)

ltl range_inv { [] (inrange(0) && inrange(1) && inrange(2)) }
/* for another N, add one inrange(i) per process */

//////////////////////////////
// LTL properties
// + sequence of commands to perform the verification
//////////////////////////////

ltl c1_mutex    { [] (ncrit <= 1) }
ltl c2_nodeadlk { [] ((trying[0] || trying[1] || trying[2]) ->
                      <> (inCS[0] || inCS[1] || inCS[2])) }
ltl c3_starv0   { [] (trying[0] -> <> inCS[0]) }
ltl c3_starv1   { [] (trying[1] -> <> inCS[1]) }
ltl c3_starv2   { [] (trying[2] -> <> inCS[2]) }
ltl c4_overtake { [] !bad }
/* (for another N, adapt the per-process formulas above) */

/* Verification (shell):
   Safety (C1, C4; the assert in enter_cs() also checks C1):
     spin -a model.pml
     gcc -O2 -DSAFETY -o pan pan.c
     ./pan -N c1_mutex
     ./pan -N c4_overtake
   Liveness (C2, C3) need weak fairness and acceptance-cycle search:
     gcc -O2 -DNFAIR=3 -o pan pan.c
     ./pan -a -f -N c2_nodeadlk
     ./pan -a -f -N c3_starv0      (same for c3_starv1, c3_starv2)
   If a property fails: ./pan -r  or  spin -t -p -g model.pml
   (add -DVECTORSZ=... or -DCOLLAPSE if memory is an issue)             */

#else

//////////////////////////////
// Model of the algorithm considering shutdown behaviour
//////////////////////////////

//global vars
byte s[N];

//ghost vars (ncrit, inCS, trying, ovt, crashed declared above)

/* A process may, at any point, return to its remainder and halt:
   its register becomes (and stays) 0.                                  */
inline crash_point()
{
  if
  :: skip
  :: d_step {
       s[_pid] = 0; crashed[_pid] = true; trying[_pid] = false;
       if
       :: inCS[_pid] -> inCS[_pid] = false; ncrit--
       :: else -> skip
       fi
     };
     goto halted
  fi
}

active [N] proctype P()
{
  byte j, k; bool ok, found;

  do
  :: true ->
     crash_point();
     /* remainder */
     skip;

     d_step { s[_pid] = 1; trying[_pid] = true };
     crash_point();

     await_forall(0, N, s[j] < 3);
     crash_point();
     s[_pid] = 3;
     crash_point();
     exists_other(s[j] == 1);
     if
     :: found -> s[_pid] = 2;
                 crash_point();
                 await_exists_other(s[j] == 4)
     :: else  -> skip
     fi;
     crash_point();
     s[_pid] = 4;
     crash_point();
     await_forall(0, _pid, s[j] < 2);
     crash_point();

     enter_cs();
     /* critical section */
     crash_point();            /* may fail inside the critical section */
     leave_cs();

     crash_point();
     await_forall(_pid + 1, N, (s[j] < 2 || s[j] == 4));
     crash_point();
     s[_pid] = 0
  od;
halted:
  skip                          /* halted process: s[_pid] stays 0 forever */
}

//////////////////////////////
// LTL properties
// + sequence of commands to perform the verification
//////////////////////////////

ltl c1_mutex    { [] (ncrit <= 1) }
ltl c2_nodeadlk { [] ((trying[0] || trying[1] || trying[2]) ->
                      <> (inCS[0] || inCS[1] || inCS[2]
                          || (crashed[0] && crashed[1] && crashed[2]))) }
/* a process that expresses interest eventually enters, unless it halts */
ltl c3_starv0   { [] (trying[0] -> <> (inCS[0] || crashed[0])) }
ltl c3_starv1   { [] (trying[1] -> <> (inCS[1] || crashed[1])) }
ltl c3_starv2   { [] (trying[2] -> <> (inCS[2] || crashed[2])) }
ltl c4_overtake { [] (ovt[0] <= 1 && ovt[1] <= 1 && ovt[2] <= 1) }

/* Verification (set SIMPLE to 0): same commands as for the simple model.
   C5 (shutdown safety) = C1-C4 still hold in this model, where crashes can
   occur at any point (including inside the critical section).
     spin -a model.pml
     gcc -O2 -DSAFETY -o pan pan.c ; ./pan -N c1_mutex ; ./pan -N c4_overtake
     gcc -O2 -DNFAIR=3 -o pan pan.c ; ./pan -a -f -N c3_starv0   (etc.)   */

#endif