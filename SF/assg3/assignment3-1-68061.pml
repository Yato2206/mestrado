/*
   Software Reliability Course
   Masters Course on CSE
   Ciencias.ULisboa
   Fall 2026

   Assignment 3, Problem 1

   Instructor: Antonia Lopes
   Student: Ricardo Pinto
   
  This model addresses an algorithm for the mutual exclusion problem.

  Algoritmo original:

     1 Shared variables:
     2   s[i] an atomic register for each process i,
     3   initially 0
     4
     5 Process i:
     6 while true do
     7
     8     ... remainder ...
     9
    10     (expressing interest in entering)
    11     s[i] := 1
    12
    13     (waiting)
    14     await (forall j | s[j] < 3)
    15     s[i] := 3
    16     if (exists j != i | s[j] = 1)
    17         s[i] := 2
    18         await (exists j != i | s[j] = 4)
    19     fi
    20     s[i] := 4
    21     await (forall j < i | s[j] < 2)
    22
    23     (entering)
    24     ... critical section ...
    25
    26     (exiting)
    27     await (forall j > i | s[j] < 2 or s[j] = 4)
    28     s[i] := 0
    29 od

  O ficheiro contém dois modelos, escolhidos por SIMPLE (linha "#define SIMPLE"):
    SIMPLE 1 : algoritmo sem falhas;
    SIMPLE 0 : SHUTDOWN - um processo pode, em qualquer ponto, voltar à secção
               não crítica e parar, passando o seu registo a valer 0 (C5).

  Os testes "forall" e "exists" não são atómicos: os registos são lidos um de
  cada vez, por ordem crescente do índice. Os números nos comentários dentro
  dos processos são as linhas do algoritmo acima.

  Cada verificação reproduz-se assim:

    spin -a assignment3-1-68061.pml
    gcc -O2 -DSAFETY -DCOLLAPSE -o pan pan.c            (segurança)
    gcc -O2 -DNFAIR=5 -DCOLLAPSE -o pan pan.c           (vivacidade)
    ./pan -m2000000 -N <propriedade>                    (segurança)
    ./pan -a -f -m2000000 -w26 -N <propriedade>         (vivacidade)

    <propriedade> é o nome de uma das fórmulas LTL. A lista completa de comandos
    e os resultados esperados estão no fim de cada secção de propriedades.

  No modelo com falhas (SIMPLE 0), o "#define VERIFICA_ASSERT" tem de estar
  comentado; no modelo simples (SIMPLE 1) deve estar ativo.
  */


#define SIMPLE 1  /* Set SIMPLE to 1 for the simple model                  */
//#define SIMPLE 0/* Set SIMPLE to 0 for the model considering shutdown.   */

#define  N  3 // number of processes      
    
//other required definitions

/**
 * Ativa o assert de exclusão mútua em enter_cs().
 * Comentar no modelo com falhas para qualquer propriedade: aí C1 é violada
 * e o assert interromperia a procura antes de a propriedade ser avaliada.
 */
#define VERIFICA_ASSERT

/** Modelo com falhas: permitir falhas apenas num ponto k (0..10). */
// #define CRASHMASK (1 << 6)

/** Limite de ultrapassagens de um processo por outro, testado em C4. Default a 1 */
#ifndef BOUND
#define BOUND 1
#endif

/** Número máximo de processos que podem falhar (modelo com falhas). */
#ifndef MAXCRASH
#define MAXCRASH 1
#endif

/** Máscara dos pontos de falha ativos: bit k = ponto k. 2047 = todos. */
#ifndef CRASHMASK
#define CRASHMASK 2047
#endif

/** Verdadeiro se o registo s[x] está no intervalo [0..4]. */
#define inrange(x)  (s[x] >= 0 && s[x] <= 4)

/**
 * await (forall j em [lo,hi) | cond(s[j])).
 * Lê um registo de cada vez; quando um teste falha, a leitura recomeça
 * (espera ativa). Usa as variáveis locais j e ok do processo.
 * Não é atómico, de propósito: outros processos podem escrever entre leituras.
 *
 * @param lo   primeiro índice (incluído)
 * @param hi   último índice (excluído)
 * @param cond condição sobre s[j]
 */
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

/**
 * Uma única passagem de: exists j != _pid | cond(s[j]).
 * O resultado fica na variável local found. Não é atómico.
 *
 * @param cond condição sobre s[j]
 */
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

/**
 * await (exists j != _pid | cond(s[j])), com espera ativa. Não é atómico.
 *
 * @param cond condição sobre s[j]
 */
inline await_exists_j_ne_pid(cond)
{
  do
  :: exists_j_ne_pid(cond);
     if
     :: found -> break
     :: else -> skip
     fi
  od
}

/**
 * Imprime os registos (linhas "MSC:" dos contraexemplos). Só deve ser usado
 * dentro de um d_step. No fim, coloca k a 0: k é uma variável morta e um valor
 * residual multiplicaria o número de estados.
 */
inline print_s()
{
  printf("s ="); k = 0;
  do
  :: k < N -> printf(" %d", s[k]); k++
  :: else -> break
  od;
  printf("\n"); k = 0
}

/**
 * Linha 11: manifesta interesse em entrar (s[_pid] = 1).
 * d_step: a única ação partilhada é a escrita no registo; o resto são
 * variáveis fantasma, que têm de mudar no mesmo instante para as
 * propriedades serem exatas.
 */
inline expressa_interesse()
{
  d_step {
    s[_pid] = 1; trying[_pid] = true; ntrying++;
    printf("MSC: P%d quer entrar, ", _pid); print_s()
  }
}

/**
 * Registo (fantasma) da entrada na secção crítica e contagem das
 * ultrapassagens. Não lê nem altera s[], logo o d_step não esconde nenhum
 * entrelaçamento do algoritmo.
 */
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
                          printf("MSC: P%d ultrapassa P%d pela %d.a vez\n",
                                 _pid, k, ovt[k*N+_pid])
                     :: else -> skip
                     fi
                :: else -> skip
                fi;
                k++
    :: else -> break
    od;
    printf("MSC: P%d entra na seccao critica, ", _pid); print_s();
    k = 0
  };
#ifdef VERIFICA_ASSERT
  assert(ncrit == 1)
#endif
}

/** Registo (fantasma) da saída da secção crítica. */
inline leave_cs()
{
  d_step { inCS[_pid] = false; ncrit--; printf("MSC: P%d sai da seccao critica\n", _pid) }
}

#if SIMPLE

//////////////////////////////	
// Simple Model of the Algorithm
//////////////////////////////	

//global vars 

/**
 * Registos partilhados: s[i] só é escrito por Pi; valor inicial 0.
 * Tamanho N (um por processo). Os valores estão em [0..4], o que caberia num
 * byte; usa-se int para que um valor errado (ex.: -1) não seja truncado e a
 * verificação do intervalo tenha significado.
 */
int s[N];

//ghost vars 

//ghost vars 
byte ncrit;                     // Número de processos na secção crítica (0..N).
byte ntrying;                   // Processos que escreveram s=1 e ainda não entraram (0..N).
bool inCS[N];                   // inCS[i]: Pi está na secção crítica.
bool trying[N];                 // trying[i]: Pi manifestou interesse e ainda não entrou.
bool bad;                       // Algum processo foi ultrapassado mais de BOUND vezes.
/**
 * ovt[i*N+j]: entradas de Pj desde que Pi manifestou interesse.
 *
 * Dimensão: matriz N por N linearizada, porque o Promela não tem vetores
 * bidimensionais. Os valores observados são no máximo 2, pelo que um byte chega.
 */
byte ovt[N*N];

/**
 * Processo Pi, com i = _pid. São criadas N instâncias.
 * Variáveis locais: j (índice das leituras), k (ciclo das ghost
 * variables), ok e found (resultados de forall e exists).
 * As etiquetas Remainder e CS permitem referências remotas (P[0]@CS).
 */
active [N] proctype P ()
{  
 byte j, k; bool ok, found;

  do                                                      //  6: while true do 
  :: true ->
Remainder:
    skip;                                                 // 8
    expressa_interesse();                                 // 11

    await_forall_j(0, N, s[j] < 3);                       // 14
    s[_pid] = 3;                                          // 15
    exists_j_ne_pid(s[j] == 1);                           // 16
    if
      :: found -> s[_pid] = 2;                            // 17
        await_exists_j_ne_pid(s[j] == 4)                  // 18
      :: else  -> skip
    fi;                                                   // 19
    s[_pid] = 4;                                          // 20
    await_forall_j(0, _pid, s[j] < 2);                    // 21

    enter_cs();                                           // 23
CS:  
    skip;                                                 // 24 secção crítica 
    leave_cs();                                           // 26

    await_forall_j(_pid + 1, N, (s[j] < 2 || s[j] == 4)); // 27
    s[_pid] = 0                                           // 28
  od                                                      // 29: od
}

//////////////////////////////	
// LTL properties
// + sequence of commands to perform the verification
//////////////////////////////		

/* As fórmulas estão escritas para N = 3. Cada verificação escolhe uma com -N. */

// Invariante: todos os registos estão em [0..4].
ltl range_inv    { [] (inrange(0) && inrange(1) && inrange(2)) }

// C1: nunca há mais do que um processo na secção crítica.
ltl c1_mutex     { [] (ncrit <= 1) }

// C1 com etiquetas e referências remotas (não depende das variáveis fantasma).
ltl c1_mutex_lbl { [] (!(P[0]@CS && P[1]@CS) && !(P[0]@CS && P[2]@CS) && !(P[1]@CS && P[2]@CS)) }

// C2: se alguém quer entrar, alguém acaba por entrar.
ltl c2_nodeadlk  { [] ((ntrying > 0) -> <> (ncrit > 0 || ntrying == 0)) }

// C3: quem manifesta interesse acaba por entrar (um por processo).
ltl c3_starv0    { [] (trying[0] -> <> inCS[0]) }
ltl c3_starv1    { [] (trying[1] -> <> inCS[1]) }
ltl c3_starv2    { [] (trying[2] -> <> inCS[2]) }

// C4: ninguém é ultrapassado mais de BOUND vezes pelo mesmo processo.
ltl c4_overtake  { [] !bad }

/*
 * Justiça forte codificada na fórmula. Desativada: com três premissas o
 * tradutor LTL do SPIN não terminou em tempo útil. Além disso, neste modelo
 * as esperas são ativas (um processo está sempre habilitado), pelo que a
 * justiça forte coincide com a fraca (opção -f).
 */

/*
 * SEQUÊNCIAS DE VERIFICAÇÃO (SIMPLE 1)
 *
 * Exclusão mútua por assert e estados finais inválidos (errors: 0):
 *   spin -a assignment3-1-68061.pml
 *   gcc -O2 -DNOCLAIM -DCOLLAPSE -o pan pan.c
 *   ./pan -m2000000
 *
 * Propriedades de segurança:
 *   spin -a assignment3-1-68061.pml
 *   gcc -O2 -DSAFETY -DCOLLAPSE -o pan pan.c
 *   ./pan -m2000000 -N range_inv        (errors: 0)
 *   ./pan -m2000000 -N c1_mutex         (errors: 0)
 *   ./pan -m2000000 -N c1_mutex_lbl     (errors: 0)
 *   ./pan -m2000000 -N c4_overtake      (errors: 1; com BOUND 2, errors: 0)
 *
 * Contraexemplo de C4 (depois do comando que o violou):
 *   ./pan -r -S -N c4_overtake
 *
 * Vivacidade, sem justiça (errors: 1) e com justiça fraca (errors: 0):
 *   spin -a assignment3-1-68061.pml
 *   gcc -O2 -DNFAIR=5 -DCOLLAPSE -o pan pan.c
 *   ./pan -a -m2000000 -N c2_nodeadlk
 *   ./pan -a -f -m2000000 -w26 -N c2_nodeadlk
 *   (repetir os dois últimos com c3_starv0, c3_starv1 e c3_starv2)
 */

#else 

//////////////////////////////	
// Model of the algorithm considering shutdown behaviour
//////////////////////////////	

//global vars 

// Registos partilhados (ver o modelo simples). Um processo falhado fica com 0. 
int s[N];

//ghost vars 

//ghost vars 
byte ncrit;                     // Número de processos na secção crítica (0..N).
byte ntrying;                   // Processos interessados que não entraram nem falharam.
bool inCS[N];                   // inCS[i]: Pi está na secção crítica.
bool trying[N];                 // trying[i]: Pi manifestou interesse e ainda não entrou.
bool bad;                       // Algum processo foi ultrapassado mais de BOUND vezes.
bool crashed[N];                // crashed[i]: Pi falhou.
byte ncrashed;                  // Número de processos que falharam (0..MAXCRASH).
bool crashInCS;                 // Cobertura: falha dentro da secção crítica.
bool crashTrying;               // Cobertura: falha enquanto tentava entrar.
/** ovt[i*N+j]: entradas de Pj desde que Pi manifestou interesse (ver modelo simples). */
byte ovt[N*N];

/**
 * Ponto de falha: o processo pode continuar ou falhar e parar.
 * d_step: a falha é um único acontecimento (o registo passa a 0 e as
 * variáveis fantasma são atualizadas). O limite MAXCRASH é testado dentro do
 * mesmo passo; fora dele, dois processos poderiam passar o teste e ambos
 * falhar. Não são precisos pontos de falha a meio de uma leitura, porque as
 * leituras não alteram variáveis partilhadas.
 *
 * @param id número do ponto de falha (0..10)
 */
inline crash_point(id)
{
  if
  :: skip
  :: d_step {
       (ncrashed < MAXCRASH && ((CRASHMASK >> id) & 1));
       printf("MSC: P%d FALHA no ponto %d, ", _pid, id); print_s();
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

/**
 * Processo Pi sujeito a falhas. São criadas N instâncias; as variáveis
 * locais são as do modelo simples.
 */
active [N] proctype P ()
{
  byte j, k; bool ok, found;

  do                                                      //  6: while true do
  :: true ->
     crash_point(0);
Remainder:
     skip;                                                 // 8
     expressa_interesse();                                 // 11
     crash_point(1);

     await_forall_j(0, N, s[j] < 3);                       // 14
     crash_point(2);
     s[_pid] = 3;                                          // 15
     crash_point(3);
     exists_j_ne_pid(s[j] == 1);                           // 16
     if
       :: found -> s[_pid] = 2;                            // 17
                    crash_point(4);
          await_exists_j_ne_pid(s[j] == 4)                 // 18
       :: else  -> skip
     fi;                                                   // 19
     crash_point(5);
     s[_pid] = 4;                                          // 20
     crash_point(6);
     await_forall_j(0, _pid, s[j] < 2);                    // 21
     crash_point(7);

     enter_cs();                                           // 23
CS:
     skip;                                                 // 24 secção crítica
     crash_point(8);
     leave_cs();                                           // 26

     crash_point(9);
     await_forall_j(_pid + 1, N, (s[j] < 2 || s[j] == 4)); // 27
     crash_point(10);
     s[_pid] = 0                                           // 28
  od;                                                      // 29: od
halted:
  skip                                                    // parado: s[_pid] fica 0
}

//////////////////////////////  
// LTL properties
// + sequence of commands to perform the verification
//////////////////////////////  

/** As fórmulas estão escritas para N = 3. */

// Invariante: todos os registos estão em [0..4].
ltl range_inv    { [] (inrange(0) && inrange(1) && inrange(2)) }

// C1: exclusão mútua.
ltl c1_mutex     { [] (ncrit <= 1) }

// C1 com etiquetas e referências remotas.
ltl c1_mutex_lbl { [] (!(P[0]@CS && P[1]@CS) && !(P[0]@CS && P[2]@CS) && !(P[1]@CS && P[2]@CS)) }

// C2: alguém entra, ou deixa de haver interessados (todos falharam).
ltl c2_nodeadlk  { [] ((ntrying > 0) -> <> (ncrit > 0 || ntrying == 0)) }

// C3: quem manifesta interesse acaba por entrar, a menos que falhe.
ltl c3_starv0    { [] (trying[0] -> <> (inCS[0] || crashed[0])) }
ltl c3_starv1    { [] (trying[1] -> <> (inCS[1] || crashed[1])) }
ltl c3_starv2    { [] (trying[2] -> <> (inCS[2] || crashed[2])) }

// C4: ultrapassagem limitada por BOUND.
ltl c4_overtake  { [] !bad }

// Cobertura (TÊM de ser violadas): as falhas são de facto alcançáveis.
ltl cov_crash_cs  { [] !crashInCS }
ltl cov_crash_try { [] !crashTrying }

/*
 * SEQUÊNCIAS DE VERIFICAÇÃO
 * Antes: pôr SIMPLE a 0 e comentar "#define VERIFICA_ASSERT".
 *
 * Segurança:
 *   spin -a assignment3-1-68061.pml
 *   gcc -O2 -DSAFETY -DCOLLAPSE -o pan pan.c
 *   ./pan -m2000000 -N cov_crash_cs     (errors: 1)
 *   ./pan -m2000000 -N cov_crash_try    (errors: 1)
 *   ./pan -m2000000 -N range_inv        (errors: 0)
 *   ./pan -m2000000 -N c1_mutex         (errors: 1)
 *   ./pan -m2000000 -N c1_mutex_lbl     (errors: 1)
 *   ./pan -m2000000 -N c4_overtake      (errors: 1; com BOUND 2, errors: 0)
 *
 * Contraexemplo de C1:
 *   ./pan -i -m2000000 -N c1_mutex
 *   ./pan -r -S -N c1_mutex
 *
 * Vivacidade com justiça fraca (errors: 1 em todas):
 *   gcc -O2 -DNFAIR=5 -DCOLLAPSE -o pan pan.c
 *   ./pan -a -f -m2000000 -w26 -N c2_nodeadlk
 *   (repetir com c3_starv0, c3_starv1 e c3_starv2)
 *
 * Localização das falhas: descomentar "#define CRASHMASK (1 << 6)" e trocar
 * 6 pelo ponto pretendido (0..10). C1 é violada nos pontos 6 a 9; C2 nos
 * pontos 1, 2, 3, 5, 6, 7, 8 e 9.
 *
 * Conclusão (C5): o algoritmo não é imune a este tipo de falha.
 */

#endif