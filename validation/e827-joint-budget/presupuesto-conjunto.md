# Erdős 827. Presupuesto de incidencias y conjuntos ortocéntricos

Para un conjunto contraejemplo de 37 puntos en posición general, con la notación de las notas 1803323, 1806865, 1809467 y 1810857, se obtiene
\[
456D+592P+2940H\le 5\,772\,444.
\]
Aquí \(D\) es el déficit de la reducción, \(P\) cuenta paralelogramos y \(H\) cuenta conjuntos ortocéntricos de cuatro puntos. La mejora consiste en cargar los conjuntos ortocéntricos a los triples que contienen y controlar el costo de las caras de multiplicidad alta.

## Exceso y presupuesto conjunto

Sea \(Q\) el número de cuádruples malos. Un cuádruple es malo si contiene dos triángulos del mismo radio circunscrito. Para un triple \(U\), sea \(d(U)\) el número de cuádruples malos que lo contienen. Su exceso es \(x(U)=\binom{d(U)}2-2d(U)+3\ge0\). Se tiene
\[
X=\sum_U x(U)=W-8Q+23310.
\]
Para un conjunto \(Y\) de cinco puntos, \(a(Y)\) cuenta sus cuádruples malos. Se toma \(\Delta=\sum_Y\max(a(Y)-1,0)\) y \(W=\sum_Y\binom{a(Y)}2\). Sea \(F\) el número de caras parciales con \(2\le a(Y)\le4\). En una cara con \(a\ge1\), la contribución a \(5\Delta-2W\) es \((a-1)(5-a)\), así que \(5\Delta-2W\ge3F\).

El número \(K\) cuenta los pares de triángulos del mismo radio que comparten un punto y cuya unión de cinco puntos contiene algún cuádruple malo. Cada uno de los \(E\) conjuntos limpios requiere al menos un par de la misma clase de solapamiento. Por tanto \(S\ge4T+2E+2K\). Eliminar \(S,E,\Delta,W,T\) mediante \(S+18D\le803862\), \(E+33Q=435897+\Delta\), \(T=Q+P+5H\) y \(2T+D=22644\) da el presupuesto conjunto
\[
8X+12F+20K\le B,\qquad B=5802192-458D-596P-2980H.
\]

## Conjuntos completos de seis puntos sin un conjunto ortocéntrico

Llamemos completo a un conjunto cuyos cuádruples son todos malos. Para cada conjunto completo \(C\) de seis puntos, \(t(C)\) cuenta sus triples de grado tres. Para una cara completa de cinco puntos \(Y\), \(m(Y)\) es el número de conjuntos completos de seis puntos que contienen \(Y\), y \(k(Y)\) cuenta los pares del mismo radio cuya unión es \(Y\). Asignamos a \(C\) el peso \(w(C)=\sum_{Y\subset C}k(Y)/m(Y)\). En cualquier subfamilia de conjuntos completos, el peso total es a lo sumo \(K\).

Si \(C\) no contiene un conjunto ortocéntrico, el grafo sobre sus 20 triángulos que une pares del mismo radio con una arista común es libre de triángulos. La cota de vértices a distancia dos de las notas anteriores da al menos cinco pares de triángulos del mismo radio que comparten un punto. La nota 1806865 muestra que al menos dos pares quedan fuera de una cara de cinco puntos cualquiera, y la nota 1810857 refuerza ese conteo.

Una cara de \(C\) es compartida cuando \(m(Y)\ge2\). Cada triple de grado tres debe contener el vértice omitido por cada cara compartida. En caso contrario, los dos puntos adicionales de la cara y los dos puntos distintos que la extienden dan al triple al menos cuatro vecinos. Con cero caras compartidas, \(t(C)\le20\) y \(w(C)\ge5\). Con una, \(t(C)\le10\) y \(w(C)\ge2\). Con al menos dos, \(t(C)\le4\). Si además todas las multiplicidades de sus caras son como máximo 25, entonces \(w(C)\ge5/25\) y \(t(C)\le20w(C)\). Como \(m(Y)\le32\) siempre, en los casos restantes \(w(C)\ge5/32\) y \(t(C)\le20w(C)+1\).

Para contar las excepciones, consideremos caras \(Y\) con \(m(Y)\ge26\). Sus diez triples satisfacen \(d(U)\ge m(Y)+2\ge28\). Dado \(U\), una cara completa que lo contiene se obtiene eligiendo dos de sus \(d(U)\) vecinos. Cada cara elegida tiene multiplicidad a lo sumo \(d(U)-2\). Para \(28\le d\le34\),
\[
\binom d2(d-2)\le40\left(\binom d2-2d+3\right).
\]
Al contar por los diez triples de cada cara resulta \(\sum_{Y:m(Y)\ge26}m(Y)\le4X\). Cada conjunto completo con alguna de esas caras aparece al menos una vez en la suma. Por tanto el total de triples de grado tres en conjuntos completos sin una cuaterna ortocéntrica satisface \(N_{\mathrm{ord}}\le20K+4X\).

## Conjuntos completos de seis puntos con un conjunto ortocéntrico

Fijemos un conjunto ortocéntrico \(O\). Sobre los puntos \(r\) que hacen completo \(O\cup\{r\}\), construimos el grafo con aristas \(rs\) cuando \(O\cup\{r,s\}\) es completo. Escribamos \(t,e,\ell\) para sus vértices, aristas y vértices de grado uno. Para \(t\le2\) hay como máximo un conjunto completo de seis puntos que contiene \(O\), con a lo sumo 20 triples.

Para \(t\ge3\), ningún triple de \(O\) tiene grado tres, porque tiene a los \(t\) puntos externos y al cuarto punto de \(O\) como vecinos. Un triple formado por dos puntos de \(O\) y \(r\) tiene grado al menos \(2+\deg(r)\). Solo puede contribuir en un conjunto completo de seis puntos si \(r\) es hoja, y entonces lo hace en un solo conjunto por cada uno de los seis pares de \(O\). Los triples formados por un punto de \(O\) y ambos extremos de una arista contribuyen a lo sumo \(4e\). En total hay como máximo \(4e+6\ell\) incidencias.

Cada hoja tiene \(t-2\) no vecinos. Contar esas incidencias en el grafo complementario da \(2e+(t-2)\ell\le t(t-1)\). Los cuatro triples de \(O\) aportan un exceso \(X_O\ge4\binom{t-1}2\). Para \(t=3\) y \(t=4\) la cota de incidencias da 24 y 32 respectivamente. Para \(t\ge5\), se tiene \(4e+6\ell\le2t(t-1)\le8\binom{t-1}2\le2X_O\). En los tres casos y para \(t\le2\) las incidencias son a lo sumo \(2X_O+20\).

Un triple puede pertenecer a un solo conjunto ortocéntrico, porque su cuarto punto es el ortocentro del triángulo. Así \(\sum_O X_O\le X\). Todo conjunto completo que contiene algún \(O\) se cuenta al menos una vez en esta suma de incidencias. Su contribución total es \(N_{\mathrm{ort}}\le2X+20H\).

## Cota final

Se usan \(4Q\le N_{\mathrm{ord}}+N_{\mathrm{ort}}+15540+2X+12F\) y el conteo de triples afectados de la nota 1803323. La recta soporte deja al menos \(4Q-15540-2X\) triples de grado tres. Para cada triple de grado tres que no da un conjunto completo de seis puntos, las caras parciales lo cuentan por una intersección de dos cuádruples malos o por una vecindad de tres puntos en el grafo de cuádruples que pasan por un par fijo. La suma por cara con \(a=2,3,4\) está acotada por \(\binom a2+\binom a3+\binom a2(5-a)/3\le12\). Este paso solo usa el hipergrafo de cuádruples malos.

Al sustituir las cotas nuevas, \(4Q\le15540+8X+12F+20K+20H\le15540+B+20H\). Esto da la desigualdad anunciada. Como \(D\) es par, resulta \(D\le12658\) en general y \(D\le12452\) cuando \(P\ge154\) y \(H\ge1\). La formalización del teorema de 37 puntos aún requiere resolver las ramas geométricas restantes.

El archivo Erdos827JointBudget.lean verifica el doble conteo abstracto de las caras, las desigualdades de carga y las cotas aritméticas, a partir de las hipótesis geométricas e incidencias descritas arriba.

- [Problema 827 y resultados publicados](https://www.erdosproblems.com/827)
- [Martínez y Roldán-Pensado, *Points defining triangles with distinct circumradii*](https://arxiv.org/abs/1402.6276)
