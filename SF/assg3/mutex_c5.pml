/* ------------------------------------------------------------------
   C5 (shutdown safety): fault-injection model of the mutual exclusion
   algorithm.  Any process may, at any point where it is not in the
   middle of a read-only scan, "return to its noncritical section and
   halt": its register becomes 0 and stays 0.

   Parameters (override with  spin -a -DN=2 -DMAXCRASH=2 ... mutex_c5.pml):
     N         number of processes                       (default 3)
     MAXCRASH  max. number of processes that may fail    (default 1)
               MAXCRASH=0 is the failure-free reference model
     BOUND     overtaking bound tested by C4             (default 1)
     W         process watched by the starvation test C3 (default 0)
     CRASHMASK bit k set = failure allowed at failure point k   (default: all 11)
     NOASSERT  define it to drop the assert in enter_cs (liveness runs)
   ------------------------------------------------------------------ */

#ifndef N
#define N 3
#endif
#ifndef MAXCRASH
#define MAXCRASH 1
#endif
#ifndef BOUND
#define BOUND 1
#endif
#ifndef W
#define W 0
#endif
#ifndef CRASHMASK
#define CRASHMASK 2047   /* bit k enabled = failure allowed at failure point k (0..10) */
#endif

/* ---------- await helpers: non-atomic scans, increasing order ---------- */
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

/* ---------- shared registers and ghost variables ---------- */
byte s[N];               /* s[i] is written only by P_i, initially 0     */

byte ncrit;              /* processes currently in their critical section */
byte ntrying;            /* processes that wrote s=1 and have not entered */
byte ncrashed;           /* processes that have failed                    */
bool inCS[N];
bool trying[N];
bool crashed[N];
byte ovt[N*N];           /* ovt[i*N+j]: entries by j since i got interested */
bool bad;                /* some process was overtaken more than BOUND times */
bool crashInCS;          /* coverage: a process failed inside its CS         */
bool crashTrying;        /* coverage: a process failed while trying          */

/* ---------- ghost bookkeeping around the critical section ---------- */
inline enter_cs()
{
  d_step {
    trying[_pid] = false; ntrying--;
    inCS[_pid] = true;    ncrit++;
    k = 0;
    do
    :: k < N ->
         ovt[_pid*N+k] = 0;
         if
         :: k != _pid && trying[k] ->
              ovt[k*N+_pid]++;
              if
              :: ovt[k*N+_pid] > BOUND -> bad = true
              :: else -> skip
              fi
         :: else -> skip
         fi;
         k++
    :: else -> break
    od
  };
#ifndef NOASSERT
  assert(ncrit == 1)
#endif
}

inline leave_cs()
{
  d_step { inCS[_pid] = false; ncrit-- }
}

/* ---------- failure injection ----------
   The failure is one atomic step: the register is reset to 0 and the
   process halts.  A process that was in its CS leaves it; a process that
   was trying stops trying.  Failure points are placed between every two
   steps that change shared state; a crash in the middle of a read-only
   scan is equivalent to a crash at the preceding point, because a scan
   changes no shared variable.                                          */
inline maybe_crash(id)
{
  if
  :: skip
  :: d_step {
         /* the limit is tested inside the same atomic step as the failure,
            otherwise two processes could both pass the test and then fail */
         (ncrashed < MAXCRASH && ((CRASHMASK >> id) & 1));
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

  do
  :: true ->
     maybe_crash(0);
     skip;                                        /* remainder          */

     d_step { s[_pid] = 1; trying[_pid] = true; ntrying++ };
     maybe_crash(1);

     await_forall(0, N, s[j] < 3);                /* line 14            */
     maybe_crash(2);
     s[_pid] = 3;                                 /* line 15            */
     maybe_crash(3);
     exists_other(s[j] == 1);                     /* line 16            */
     if
     :: found -> s[_pid] = 2;                     /* line 17            */
                 maybe_crash(4);
                 await_exists_other(s[j] == 4)    /* line 18            */
     :: else  -> skip
     fi;
     maybe_crash(5);
     s[_pid] = 4;                                 /* line 20            */
     maybe_crash(6);
     await_forall(0, _pid, s[j] < 2);             /* line 21            */
     maybe_crash(7);

     enter_cs();
     maybe_crash(8);                               /* failure inside CS  */
     leave_cs();
     maybe_crash(9);

     await_forall(_pid + 1, N, (s[j] < 2 || s[j] == 4));   /* line 27   */
     maybe_crash(10);
     s[_pid] = 0                                  /* line 28            */
  od;
halted:
  skip                                            /* halted: s[_pid] == 0 forever */
}

/* ---------- properties ---------- */
#define wtry   (trying[W])
#define wdone  (inCS[W] || crashed[W])

/* C1: never two processes in the critical section */
ltl c1_mutex    { [] (ncrit <= 1) }
/* C2: if somebody is trying, someone eventually enters, or nobody is
       trying any more (everybody who was trying has failed)            */
ltl c2_nodeadlk { [] ((ntrying > 0) -> <> ((ncrit > 0) || (ntrying == 0))) }
/* C3: process W, once interested, enters unless it fails first */
ltl c3_starv    { [] (wtry -> <> wdone) }
/* C4: nobody is overtaken more than BOUND times by the same process */
ltl c4_overtake { [] !bad }

/* coverage checks: these are EXPECTED TO BE VIOLATED (they prove that
   the failure points are really reachable)                             */
ltl cov_crash_cs  { [] !crashInCS }
ltl cov_crash_try { [] !crashTrying }
