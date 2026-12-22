/* Leader election in a unidirectional ring (the algorithm of the exercise) */

#ifndef N
#define N 5                     /* number of processes, 2 <= N <= MAXN */
#endif
#define MAXN 6                  /* upper bound; the LTL formulas rely on it */

/* At most N messages exist at any time, so a send never blocks */
chan q[N] = [N] of { byte };

/* global vars: leader[i] is the 'leader' variable of the node in position i */
bit leader[MAXN];               /* unused positions stay 0 */

/* ghost vars (only used by the properties) */
byte nLeaders = 0;              /* number of nodes that declared themselves leader */
byte nKnow    = 0;              /* number of nodes with maxId == N (the largest id) */
byte inflight = 0;              /* messages sent and not yet received */
byte leaderId = 0;              /* id of the node that declared itself leader */

proctype Node (chan inp, outp; byte myId; byte pos)
{
    byte maxId, j;

    atomic {                                    /* lines 1-4 */
        leader[pos] = 0;
        maxId = myId;
        if
        :: myId == N -> nKnow++
        :: else
        fi;
        inflight++;
        outp!myId
    }

end:                                            /* waiting here forever is expected */
    do
    :: atomic {                                 /* line 5 */
           inp?j;
           inflight--;
           if                                   /* lines 6-7 */
           :: j == myId ->
                  leader[pos] = 1;
                  nLeaders++;
                  leaderId = myId
           :: else
           fi;
           if                                   /* lines 8-10 */
           :: j > maxId ->
                  maxId = j;
                  if
                  :: maxId == N -> nKnow++
                  :: else
                  fi;
                  inflight++;
                  outp!j
           :: else
           fi;
           j = 0                                /* reset to reduce the state space */
       }
    od
}

/* 'timeout' becomes true only when no other statement can execute,
   so this checks the state in which the ring comes to rest */
active proctype Monitor ()
{
    timeout ->
        assert(inflight == 0 && nLeaders == 1 && leaderId == N && nKnow == N)
}

/*----------------------------------------------------------
    init process that randomizes the process numbers
    from 1 to N (Fisher-Yates shuffle: every permutation
    is explored by the verifier)
----------------------------------------------------------*/
init {
    byte ids[N];
    byte i, k, tmp;

    atomic {
        for (i : 0 .. N-1) {
            ids[i] = i + 1
        }
        for (i : 0 .. N-2) {
            select (k : i .. N-1);
            tmp = ids[i];
            ids[i] = ids[k];
            ids[k] = tmp
        }
        for (i : 0 .. N-1) {
            run Node(q[i], q[(i+1) % N], ids[i], i)
        }
    }
}

//////////////////////////////
// LTL properties
//////////////////////////////

/* number of processes that currently consider themselves leader */
#define NL (leader[0] + leader[1] + leader[2] + leader[3] + leader[4] + leader[5])

/* C1: a leader is eventually elected */
ltl c1 { <> (NL > 0) }

/* C2: there is never a second leader */
ltl c2 { [] (NL <= 1) }

/* C3: eventually there is exactly one leader, and it stays that way */
ltl c3 { <> [] (NL == 1) }

/* C4: once a process is leader, it remains so */
#define STABLE(i) [] ((leader[i] == 1) -> [] (leader[i] == 1))
ltl c4 { STABLE(0) && STABLE(1) && STABLE(2) &&
         STABLE(3) && STABLE(4) && STABLE(5) }

/* sanity check, expected to FAIL: shows that a leader really is elected */
ltl sanity { [] (NL == 0) }

/* The leader is the process with the largest id */
ltl maxWins     { [] ((nLeaders > 0) -> (leaderId == N)) }

/* Agreement (weak form): eventually every process holds the leader's id */
ltl agreement   { <> [] (nKnow == N) }

/* Termination: eventually no more messages, forever */
ltl termination { <> [] (inflight == 0) }
