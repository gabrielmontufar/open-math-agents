# Erdős 827. Incidencias de los conjuntos octaédricos

Un conjunto es completo si todos sus subconjuntos de cuatro puntos contienen dos triángulos con el mismo radio circunscrito. El conteo de los conjuntos completos de seis puntos y de los que tienen un único cuádruple bueno da \(D\le12450\) en la rama con al menos 154 paralelogramos. Una de las cotas intermedias conserva costos del presupuesto de incidencias.
\[
1820D+2360P+11800H+17X+70K\le23\,030\,280.
\]
Aquí \(D\) es el déficit, \(P\) cuenta paralelogramos, \(H\) cuenta conjuntos ortocéntricos de cuatro puntos, \(X\) es el exceso de los grados de los triples y \(K\) cuenta pares de triángulos del mismo radio que comparten un punto y cuya unión de cinco puntos contiene un cuádruple malo.

## Entrada geométrica

La fuente externa es el teorema `DistinctCircumradii.octahedralHypothesis` de `Principia/DistinctCircumradii/Final.lean`. Parte de seis puntos distintos, sin ternas colineales ni cuaternas concíclicas, y exige que cada cuádruple repita un radio. Su conclusión da tres pares de puntos y un radio común a los ocho triángulos que toman un punto de cada par. El teorema `DistinctCircumradii.central_six_of_octahedral` da la simetría central. Los enunciados se cotejaron en el archivo con SHA-256 `131d8da3426838ca717991bf642551ee8fa5e2656c4952fb1babf050bd175c1b`, y la auditoría publicada registra para los dos solamente los axiomas estándar de Lean. El puente verificado aquí toma esas dos conclusiones geométricas como hipótesis.

## Unicidad de la extensión de cinco puntos

Sean \(Y\) cinco puntos y supongamos dos extensiones simétricas \(Y\cup\{x\}\) y \(Y\cup\{y\}\). Denotemos las reflexiones por \(r_s(a)=s-a\) y \(r_t(a)=t-a\), con \(s,t\) el doble de los respectivos centros.

Si \(s=t\) y \(x\ne y\), \(r_s(x)\) debe ser \(x\): si estuviera en \(Y\), el segundo conjunto, al ser invariante, también contendría \(x\). Del mismo modo \(r_s(y)=y\). La igualdad \(2x=2y=s\) contradice \(x\ne y\).

Si \(s\ne t\), al menos cuatro puntos de \(Y\) tienen imagen en \(Y\) bajo \(r_s\), porque la reflexión es inyectiva y solo hay un punto de salida en la primera extensión. De esos cuatro, al menos tres permanecen en \(Y\) tras aplicar \(r_t\). Sea \(A\) el conjunto de puntos de \(Y\) que permanecen en \(Y\) tras ambos pasos. Tanto \(A\) como su imagen por la traslación \(r_t\circ r_s\) tienen al menos tres elementos en \(Y\), así que se intersectan. Un punto de la intersección es el término medio de una progresión de tres puntos distintos de \(Y\), contradicción con la posición general.

Por tanto, cada conjunto de cinco puntos pertenece a lo sumo a un conjunto completo de seis puntos.

## Doce pares de triángulos por conjunto completo

Indexemos los ocho triángulos transversales con tres signos. Dos de ellos comparten exactamente un punto si coinciden en exactamente uno de sus tres signos. Cada transversal tiene tres compañeros de esta clase. Hay \(8\cdot3/2=12\) pares no ordenados y todos comparten el mismo radio.

La unión de cada par contiene cinco puntos y pertenece a un conjunto completo, así que cuenta en \(K\). Un par que perteneciera a dos conjuntos completos daría una cara de cinco puntos con dos extensiones, lo que excluye el lema anterior. Si \(C_6\) cuenta los conjuntos completos de seis puntos y \(N\) cuenta sus incidencias con triples de grado tres, resulta
\[
12C_6\le K,\qquad N\le20C_6,\qquad 3N\le5K.
\]

## Presupuesto restante

El conteo previo de triples y el presupuesto conjunto de las notas 1809467, 1810857 y 1817777 dan
\[
4Q\le N+15540+2X+12F,\qquad
8X+12F+20K\le5802192-458D-596P-2980H.
\]
Al combinar estas dos desigualdades con \(3N\le5K\), \(T=Q+P+5H\) y \(2T+D=22644\), queda la cota anunciada.

- Si \(D\ge12458\) y \(P\ge154\), entonces \(K\le23\) y \(C_6\le1\).
- Si \(D\ge12456\) y \(P\ge156\), entonces \(K\le8\) y \(C_6=0\).
- Si \(D\ge12452\), \(P\ge154\) y \(H\ge1\), entonces \(K\le11\) y \(C_6=0\).

## Conteo afinado de las caras parciales

Sea \(U\) un triple de grado tres y \(C=U\cup T\), donde \(T\) son sus tres vecinos. Si \(C\) no es completo, hay un cuádruple bueno y una cara parcial. Se distinguen dos casos para contar cada \(U\).

En el primero, una cara parcial \(Y\) contiene a \(U\). Se le asigna peso uno a una de esas caras. En una cara con \(a\) cuádruples malos hay a lo sumo \(\binom a2\) asignaciones, pues \(U\) es la intersección de dos cuádruples malos de \(Y\).

En el segundo, las tres caras que contienen a \(U\) son completas. Todo cuádruple bueno de \(C\) contiene a \(T\), porque un cuádruple que omite un punto de \(T\) se encuentra en una de las caras completas. Así, cada cuádruple bueno pertenece a dos caras que omiten puntos distintos de \(U\). Las dos son parciales: cada una tiene al menos tres cuádruples malos que toman dos puntos de \(T\) y los dos puntos disponibles de \(U\). Se reparte el peso uno de \(U\) entre las caras parciales. Cada contribución es como máximo \(1/2\).

Para una cara parcial \(Y\) del segundo caso, escribimos \(U=B\cup\{x\}\), con \(x\) fuera de \(Y\) y \(B\subset Y\) de tamaño dos. Los tres cuádruples \(B\) más dos elementos de \(Y\setminus B\) son malos. Su intersección determina \(B\). Para una cara con \(a\) cuádruples malos, hay por tanto a lo sumo \(\binom a3\) pares \(B\). Sea \(m(B,T)\) el número de puntos \(x\) que producen esa contribución, donde \(T=Y\setminus B\). El exceso de candidatos sobre uno por par es \(E_2=\sum_{B,T}(m(B,T)-1)_+\).

Para acotar \(E_2\), usemos el grafo \(G_B\) que une dos puntos si al agregarlos a \(B\) se obtiene un cuádruple malo. Cada candidato \(x\) tiene vecindad exactamente \(T\) de tamaño tres. Los tres vértices de \(T\) forman un triángulo. Si \(m\ge2\), los vértices de \(T\) tienen grado al menos cuatro. Para un vértice fijo \(y\) en ese grafo, las clases repetidas \(T\ni y\) usan familias disjuntas de vecinos de grado tres, porque cada uno de esos vecinos determina su propia vecindad \(T\). Cuando hay alguna clase repetida, al menos dos vecinos de \(y\) tienen grado cuatro o más y quedan fuera de esas familias. Si \(d=d(B\cup\{y\})\), la suma local de los excesos \(m-1\) es como máximo \(d-3\le\binom d2-2d+3\). Cada clase cuenta para sus tres vértices \(y\), y cada triple \(B\cup\{y\}\) permite tres elecciones de \(B\). Sumando, \(E_2\le X\).

En una cara con cuatro cuádruples malos, sea \(g\) el único punto que no pertenece a su cuádruple bueno. Todas las asignaciones del primer caso usan triples que contienen \(g\). Cada candidato externo \(x\) del segundo caso agrega un vecino a **cada uno** de esos seis triples: sus caras completas contienen todos los cuádruples de la forma \(\{g,i,j,x\}\). Por tanto, con dos candidatos externos distintos, ninguno de los seis triples puede tener grado tres. Con un solo candidato externo, hay a lo sumo cuatro pares \(B\), de modo que las contribuciones del segundo caso pesan como máximo dos. Con cero candidatos pesa únicamente el primero. En los tres casos, la carga por cara es a lo sumo ocho más la mitad de sus excesos sobre un candidato por par. Para \(a=2,3\), basta la cota \(\binom a2+\tfrac12\binom a3\) más la mitad de los excesos. Se obtiene un total de triples afectados de a lo sumo \(8F+X/2\).

## Consecuencia para el déficit

La recta soporte da al menos \(4Q-15540-2X\) triples de grado tres. Cada triple que da un conjunto completo se cuenta en \(N\). Con la cota afinada se obtiene
\[
8Q\le2N+31080+5X+16F.
\]
Al combinarla con \(3N\le5K\), el presupuesto conjunto y las identidades para \(T\), da
\[
1820D+2360P+11800H+17X+70K\le23\,030\,280.
\]

- Con \(P\ge154\), la paridad da \(D\le12454\). En el valor límite \(D=12454\), se tiene \(K\le8\) y no puede haber ningún conjunto completo de seis puntos.
- Con \(P\ge155\), se tiene \(D\le12452\).
- Con \(P\ge154\) y \(H\ge1\), se tiene \(D\le12446\).

## Conjuntos de seis puntos con un único cuádruple bueno

Sea \(L\) el número de conjuntos de seis puntos con un único cuádruple bueno. Una cara parcial de cinco puntos con cuatro cuádruples malos tiene carga a lo sumo \(13/2\) más la mitad del exceso de candidatos, salvo si pertenece a uno de esos conjuntos. En efecto, si un solo punto exterior \(x\) produce dos pares distintos \(B=\{g,b\}\), cada triple de \(Y\setminus\{g\}\) contiene al menos uno de esos dos puntos \(b\). Al añadir \(x\), forma un cuádruple malo, pues está dentro de una de las caras completas del triple \(\{g,b,x\}\). Los cuádruples con \(g,x\) también son malos. El único cuádruple bueno de \(Y\cup\{x\}\) es entonces \(Y\setminus\{g\}\). Sin esa clase de extensión, un solo punto exterior aporta a lo sumo \(1/2\), y con dos o más puntos exteriores desaparece la carga del primer caso.

Cada conjunto contado por \(L\) tiene exactamente dos caras parciales. Su cuádruple bueno pertenece a ambas. Como cada una conserva la cota de ocho, la carga total extra es a lo sumo \(3L\). Se obtiene \(8Q\le2N+31080+5X+13F+6L\).

Supongamos \(H=0\). Cada conjunto contado por \(L\) tiene un grafo sin triángulos sobre sus veinte triángulos, uniendo los del mismo radio que comparten una arista. Sus catorce cuádruples malos dan al menos catorce aristas. La cota de vértices a distancia dos da al menos cuatro pares del mismo radio que comparten un punto. La unión de cada par es una cara de cinco puntos que cuenta en \(K\). Sea \(m\) la mayor multiplicidad de una cara en estos conjuntos, con \(m=0\) si \(L=0\). Entonces \(m\le32\) y \(4L\le mK\).

Una cara que alcanza \(m\) es completa o tiene cuatro cuádruples malos. Si tiene cuatro, los seis triples que contienen \(g\) tienen dos vecinos en la cara y reciben un vecino nuevo de cada extensión. Dan al menos \(6\binom m2\) a \(X\). Si la cara es completa, cada extensión aporta un vecino a nueve de sus diez triples. Si \(r_U\) cuenta las extensiones que omiten un triple \(U\), entonces \(\sum_Ur_U=m\) y la contribución a \(X\) es al menos
\[
\sum_U\binom{m-r_U}{2}\ge10\binom m2-m(m-1)=4m(m-1).
\]
En ambos casos \(3m(m-1)\le X\).

Si \(B\le14800\), de \(8X+20K\le B\) y \(3m(m-1)\le X\) se sigue
\[
(40+18m)K\le260K+44X.
\]
Para \(m\le12\) basta comparar coeficientes. Para \(13\le m\le32\), se usa \((9m-110)14800\le3(72m-440)m(m-1)\), comprobada en ese intervalo.

Multiplicar por doce la cota de \(8Q\) y usar \(3N\le5K\), \(4L\le mK\) y esta reasignación da \(12(8Q-31080)\le13B\). Al eliminar \(Q\) y \(B\),
\[
5906D+7652P\le74\,714\,544 \qquad (H=0,\ B\le14800).
\]
La cota con término \(11800H\) fuerza \(H=0\) y \(B\le14800\) en los valores límite que quedan al comprobar las siguientes cotas pares.

- En general, \(D\le12650\).
- Con \(P\ge154\), \(D\le12450\).
- Con \(P\ge155\), \(D\le12448\).
- Con \(P\ge157\), \(D\le12446\).

El certificado Lean cubre la unicidad de la extensión, los doce pares y su conteo global. Comprueba las desigualdades locales de carga y la derivación aritmética a partir de los conteos geométricos descritos. La formalización completa del caso de 37 puntos sigue pendiente.

- [Clasificación de los conjuntos de seis puntos y código publicado](https://computoergosum.com/en/principia/lean/principia-src.tar.gz)
- [Auditoría publicada de los teoremas de clasificación](https://computoergosum.com/en/principia/lean/axioms-principia.txt)
