/*
   Software Reliability Course
   Masters Course on CSE
   Ciencias.ULisboa
   Fall 2026

   Assignment 3, Problem 2

   Instructor: Antonia Lopes
   Student: Ricardo Pinto
   
  This model addresses the Leader Election Algorithm by Chang-Roberts.

  Algoritmo original:

    1 initially do
    2   leader <- 0
    3   maxId <- id
    4   send id_i to clockwise neighbor
    5 upon receiving j do
    6   if j = id_i then
    7     leader <- 1
    8   if j > maxId then
    9     maxId <- j
   10     send j to clockwise neighbor
 
  O ficheiro contém tudo o que é necessário para as verificações. Cada
  verificação, para um dado N (2 a 6), reproduz-se assim:
 
    spin -DN=<n> -a assignment3-2-68061.pml
    gcc -O2 -o pan pan.c
    ./pan -a -N <propriedade>        (propriedades LTL; ver secção final)

    <n> é o número de processos do anel, entre 2 e 6. Por exemplo, -DN=4 verifica um anel com 4 processos.
    <propriedade> é o nome de uma das propriedades LTL do fim do ficheiro: c1, c2, c3, c4, maxWins, agreement, termination ou sanity.
 
  Verificação de deadlocks (estados finais inválidos) e do assert do Monitor:
 
    spin -DN=<n> -a assignment3-2-68061.pml
    gcc -O2 -DSAFETY -DNOCLAIM -o pan pan.c
    ./pan
    <n> é o número de processos do anel, entre 2 e 6. Por exemplo, -DN=4 verifica um anel com 4 processos.

  Para demonstrar o estado final inválido (processos à espera para sempre),
  comentar a etiqueta "end:" no proctype Node e repetir o comando anterior.
  Com a etiqueta ativa (estado deste ficheiro), a espera é declarada válida.
  */

/**
 * Número de processos do anel. Pode ser redefinido na linha de comandos
 * (por exemplo, spin -DN=4 ...). Valor por omissão: 5.
 */
#ifndef N
#define N 5     
#endif       

//other required definitions
/**
 * Limite superior assumido para N. Dimensiona o vetor leader[] e as
 * propriedades LTL, que mencionam explicitamente as posições 0 a 5.
 */
#define MAXN 6
#if N > MAXN
#error "N tem de ser menor ou igual a MAXN"
#endif

//global vars 

/**
 * Canais do anel: q[i] é a caixa de entrada do nó na posição i. O nó i envia
 * para q[(i+1) % N], ou seja, para o vizinho no sentido dos ponteiros do relógio.
 *
 * Dimensão: cada canal tem capacidade N. Cada nó envia uma mensagem no
 * arranque e só reenvia depois de receber outra, por isso nunca existem mais
 * de N mensagens em todo o anel. Assim, nenhum canal fica cheio e nenhum
 * envio bloqueia, tal como no algoritmo original, que assume envios
 * assíncronos. O tipo byte chega para os identificadores (1 a N, com N <= 6), já
 * que o byte é um inteiro de 8 bits (0 a 255).
 */
chan q[N] = [N] of { byte };

/**
 * Variável "leader" de cada nó, indexada pela posição do nó no anel
 * e não pelo identificador. Assume o valor 1 quando o nó se considera líder.
 *
 * Dimensão: um bit por nó chega (valores 0 ou 1). São MAXN posições para que
 * as propriedades LTL possam referir sempre os índices 0 a 5; as posições
 * não usadas (>= N) ficam sempre a 0.
 */
bit leader[MAXN];

//ghost vars 
byte nLeaders = 0;              // Número de nós que se declararam líder. 
byte nKnow    = 0;              // Número de nós com maxId == N (o maior identificador)
byte inflight = 0;              // Número de mensagens enviadas e ainda não recebidas
byte leaderId = 0;              // Identificador do nó que se declarou líder (0 se ainda não houver).

/**
 * Regista que um nó passou a conhecer o maior identificador.
 *
 * @param x valor de maxId acabado de atribuir
 */
inline regista_conhecimento(x)
{
    if
    :: x == N -> nKnow++
    :: else
    fi
}

/**
 * Envia um identificador ao vizinho seguinte, pelo canal outp do nó e conta
 * a mensagem como estando em trânsito.
 *
 * @param m identificador a enviar
 */
inline envia(m)
{
    inflight++;
    outp!m
}

/** Linhas 6-7: o nó recebeu o próprio identificador e declara-se líder. */
inline declara_lider()
{
    leader[pos] = 1;
    nLeaders++;
    leaderId = myId
}

/**
 * Preenche ids com 1..N e baralha-o (Fisher-Yates). O "select" escolhe não
 * deterministicamente a posição k e o Spin explora todas as escolhas, ou seja,
 * todas as N! atribuições. Usa as variáveis ids, i, k e tmp do processo init.
 */
inline baralha_ids()
{
    for (i : 0 .. N-1) {
        ids[i] = i + 1
    }
    for (i : 0 .. N-2) {
        select (k : i .. N-1);
        tmp = ids[i];
        ids[i] = ids[k];
        ids[k] = tmp
    }
}

/**
 * Nó do anel. Todos os nós executam o mesmo algoritmo.
 *
 * @param inp   canal de entrada deste nó
 * @param outp  canal de entrada do vizinho no sentido dos ponteiros do relógio
 * @param myId  identificador único (conhecido) deste nó
 * @param pos   posição do nó no anel (índice em leader[])
 *
 * Variáveis locais:
 *   maxId  maior identificador visto até agora (variável do algoritmo)
 *   j      última mensagem recebida
 */
proctype Node (chan inp, outp; byte myId; byte pos)
{  
byte maxId, j;
    /* Linhas 1-4: inicialização.
     * atomic: junta a inicialização e o primeiro envio num único passo. Só
     * escreve em estado deste nó e em variáveis fantasma, e termina com um
     * envio que nunca bloqueia. Os outros nós só o observam através da
     * mensagem.
     */
    atomic {
        leader[pos] = 0;                        // linha 2
        maxId = myId;                           // linha 3
        regista_conhecimento(myId);
        envia(myId)                             // linha 4
    }
    /* Linhas 5-10: tratamento de cada mensagem recebida.
     * A etiqueta "end:" declara válido o estado em que o nó espera por
     * mensagens para sempre, pois o algoritmo não tem um passo de terminação.
     * Se a etiqueta for comentada, o verificador de deadlocks deteta o estado como inválido.
     */
end:                                            
    do
    /* atomic: a receção, o tratamento e o eventual reenvio contam como um
     * único passo. Em cada nó, o algoritmo é uma reação indivisível a uma
     * mensagem, pelo que o atomic não esconde comportamentos e só elimina
     * entrelaçamentos irrelevantes. Não pode bloquear a meio, porque os envios
     * nunca bloqueiam (ver o dimensionamento de q[]). Só bloqueia na receção,
     * que é o primeiro passo.
     */
    :: atomic {
           inp?j;                               // linha 5
           inflight--;
           if
           :: j == myId -> declara_lider()      // linhas 6-7
           :: else
           fi;
           if
           :: j > maxId ->                      // linha 8
                  maxId = j;                    // linha 9
                  regista_conhecimento(maxId);
                  envia(j)                      // linha 10
           :: else
           fi;
           j = 0                                // repõe j a 0 para reduzir o espaço de estados
       }
    od
}

/**
 * Monitor de verificação. O "timeout" só fica verdadeiro quando mais
 * nenhum processo consegue executar, ou seja, quando o anel está em repouso.
 * Nesse estado verifica-se que não há mensagens em trânsito, que existe um
 * único líder que tem o identificador N e que todos os nós conhecem N.
 *
 * Usar na verificação de deadlocks (compilar com -DSAFETY -DNOCLAIM).
 */
active proctype Monitor ()
{
    timeout ->
        assert(inflight == 0 && nLeaders == 1 && leaderId == N && nKnow == N)
}

/*---------------------------------------------------------- 
    init process that randomize the process numbers
    from 1 to N 
----------------------------------------------------------*/

/**
 * Cria o anel: atribui os identificadores e lança os N nós, pelo que o
 * resultado da verificação não depende da ordem de instanciação.
 *
 * Dimensão: ids tem N posições (um identificador por nó); i, k e tmp são
 * variáveis auxiliares e byte chega para valores até 6.
 *
 * atomic: a criação dos nós só começa depois de os identificadores estarem
 * atribuídos e o baralhamento não é intercalado com os nós. Isto evita estados
 * intermédios sem significado e a atribuição continua a ser não determinística.
 */
init {
    byte ids[N];
    byte i, k, tmp;

    atomic {
        baralha_ids();
        for (i : 0 .. N-1) {
            run Node(q[i], q[(i+1) % N], ids[i], i)
        }
    }
}

//////////////////////////////	
// LTL properties
//////////////////////////////	

/*
 * Todas as propriedades podem estar presentes ao mesmo tempo no ficheiro:
 * só uma é verificada em cada execução, escolhida com a opção -N do pan:
 *
 *   spin -DN=<n> -a assignment3-2-68061.pml
 *   gcc -O2 -o pan pan.c
 *   ./pan -a -N <propriedade>
 *
 * Resultado esperado: "errors: 0" em todas, exceto "sanity", que deve dar
 * "errors: 1".
 */

// O líder é o nó com o maior identificador, N. 
ltl maxWins     { [] ((nLeaders > 0) -> (leaderId == N)) }

// Acordo (weak form): todos os nós acabam por ter o identificador do líder em maxId. 
ltl agreement   { <> [] (nKnow == N) }

// Terminação: acabam por não existir mensagens em trânsito. 
ltl termination { <> [] (inflight == 0) }

// Número de nós que se consideram líder neste momento. 
#define NL (leader[0] + leader[1] + leader[2] + leader[3] + leader[4] + leader[5])

// C1: eventualmente algum nó é eleito um líder.
ltl c1 { <> (NL > 0) }

/**
 * C2: nunca há mais do que um líder, ou seja, nenhum nó se declara líder
 * quando já existe um líder.
 */
ltl c2 { [] (NL <= 1) }

// C3: acaba por existir exatamente um líder e assim permanece.
ltl c3 { <> [] (NL == 1) }

/**
 * Estabilidade do nó i: se o nó i se considera líder, continua a considerar-se
 * para sempre. O parâmetro i é a posição do nó (0 a 5).
 */
#define STABLE(i) [] ((leader[i] == 1) -> [] (leader[i] == 1))

/** 
 * C4: um nó que se considera líder continua a considerar-se líder.
 * Um processo que se considera líder nunca deixa de se considerar líder.
*/ 
ltl c4 { STABLE(0) && STABLE(1) && STABLE(2) &&
         STABLE(3) && STABLE(4) && STABLE(5) }

/**
 * Verificação de sanidade, que DEVE FALHAR, já que afirma que nunca há líder.
 * O contraexemplo mostra que a eleição de facto acontece, o que dá
 * confiança de que as propriedades anteriores não são trivialmente verdadeiras 
 * (por exemplo, porque nunca chega a haver um líder).
 */
ltl sanity { [] (NL == 0) }