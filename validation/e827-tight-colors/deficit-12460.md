# Erdős 827. Déficit con 154 o más paralelogramos

En la rama con 154 o más paralelogramos, la cota anterior \(D\le 12462\) se reduce a \(D\le 12460\). Con 156 o más paralelogramos se obtiene \(D\le 12458\). Se conservan la notación, las hipótesis de posición general y los conteos de la nota 1803323. El objetivo completo es \(n(5)\le 37\).

## Conteo para un conjunto de seis puntos

Denotemos por \(P\) los paralelogramos, \(H\) los conjuntos ortocéntricos de cuatro puntos y \(Q\) los conjuntos malos de cuatro puntos. La holgura del presupuesto previo es
\[
B = 5802192-458D-596P-2980H\ge 0.
\]
Trabajamos con \(H=0\) y \(B\le2812\). Para un conjunto completo de seis puntos \(C\), todos sus subconjuntos de cuatro puntos son malos. Construimos el grafo de sus 20 triángulos, con aristas entre triángulos del mismo radio que comparten dos puntos.

El grafo es libre de triángulos. Tres vértices mutuamente adyacentes corresponderían a tres triángulos del mismo radio con una cuerda común, o a tres triángulos del mismo radio en un conjunto ortocéntrico de cuatro puntos. Tiene al menos 15 aristas, una por cada subconjunto de cuatro puntos. Dos vértices a distancia dos corresponden a triángulos del mismo radio que comparten exactamente un punto. Así, la desigualdad \(2e\le n+2k_2\) de la nota 1803323 da al menos cinco pares de ese tipo.

Fijemos una cara \(Y\) de cinco puntos, y dividamos el grafo entre los diez triángulos contenidos en \(Y\) y los diez que contienen el sexto punto \(z\). Una arista entre las dos partes une triángulos que comparten los dos vértices distintos de \(z\) del segundo. Estas aristas forman un emparejamiento. Dos vecinos del lado de \(Y\) compartirían ese mismo par y formarían un triángulo en el grafo. Dos vecinos del lado de \(z\) comparten \(z\) y algún punto de \(Y\), porque las dos parejas que toman del mismo triángulo de \(Y\) se intersectan.

Sean \(x\) el número de aristas entre partes, \(e_z\) el número de aristas dentro de los triángulos que contienen \(z\), y \(r\) el número de pares de igual radio que comparten un solo punto y cuya unión contiene \(z\). Cinco aristas dentro de \(Y\) obligan a que allí haya al menos cinco vértices no aislados, pues un grafo sin triángulos sobre cuatro vértices tiene a lo sumo cuatro aristas. Por cada arista entre partes cuyo extremo en \(Y\) tiene otra arista dentro de \(Y\), se obtiene un par contado por \(r\), distinto por el extremo en el lado de \(z\). Por tanto \(x\le5+r\).

Por cada arista entre partes cuyo extremo del lado de \(z\) tiene otra arista de ese lado, se obtiene un par contado por \(r\), distinto por el extremo en \(Y\). Así, el subgrafo del lado de \(z\) tiene a lo sumo \(10-x+r\) vértices no aislados. Sus pares a distancia dos también cuentan en \(r\). Al menos diez aristas inciden en ese lado, una por cada conjunto de cuatro puntos que contiene \(z\). Aplicando de nuevo la desigualdad de distancia dos,
\[
20\le2(x+e_z)\le 10+x+3r\le15+4r.
\]
Hay al menos dos pares cuya unión queda fuera de cualquier cara dada.

## Reparto de las incidencias globales

Para una cara completa \(Y\) de cinco puntos, \(m(Y)\) es el número de conjuntos completos de seis puntos que la contienen. Si \(m(Y)\ge j\), sus diez triples tienen grado de conjuntos malos al menos \(2+j\). Cada uno aporta al menos \(\binom{j}{2}\) al exceso \(X=W-(8Q-23310)\) de la recta soporte. Las identidades anteriores dan \(8X\le B\). Con \(B\le2812\), se tiene \(X\le351\), de modo que \(m\le8\). Como un conjunto de cinco puntos con \(m\ge7\) necesita diez triples con contribución al menos 21, todos esos triples se encuentran en una familia de tamaño a lo sumo 16. Tres conjuntos distintos de cinco puntos cubren al menos 18 triples, por inclusión-exclusión y la cota de cuatro triples comunes por par. Hay a lo sumo dos caras con \(m\ge7\), contenidas en a lo sumo 16 conjuntos completos de seis puntos.

Si \(k(Y)\) cuenta los pares de igual radio que comparten exactamente un punto y tienen unión \(Y\), asignamos a \(C\) el peso \(w(C)=\sum_{Y\subset C}840\,k(Y)/m(Y)\). Cada cara de \(C\) tiene \(m(Y)\ge1\), y 840 es múltiplo de todos los valores posibles. La suma global de pesos es a lo sumo \(840K\), donde \(K\) cuenta todos esos pares con unión no limpia, pues cada cara de multiplicidad positiva recibe carga total \(840k(Y)\).

Sea \(t(C)\) el número de triples de grado tres en \(C\) y \(s\) el número de sus caras compartidas, con \(m\ge2\). Un triple de grado tres queda fuera de toda cara compartida, pues los dos puntos de la cara que no están en el triple y las extensiones distintas de esa cara le darían al menos cuatro vecinos. Por tanto, debe contener el vértice omitido por cada cara compartida. Para \(s=0,1,2\) y \(s\ge3\), se tiene \(t(C)\le20,10,4,1\), respectivamente.

- Con \(s=0\), los cinco pares dan \(w(C)\ge4200\).
- Con \(s=1\), al menos dos pares están fuera de la única cara compartida, por lo que \(w(C)\ge2(840)+3(105)=1995\).
- Con \(s=2\) y todas las multiplicidades a lo sumo seis, \(w(C)\ge5(140)=700\).
- Con \(s\ge3\), \(w(C)\ge5(105)=525\).
- Con \(s=2\) y alguna multiplicidad al menos siete, \(w(C)\ge525\) y \(175t(C)\le w(C)+175\).

Los primeros cuatro casos dan \(175t(C)\le w(C)\). El último ocurre en a lo sumo 16 conjuntos. Si \(N=\sum_C t(C)\), tomamos la suma y obtenemos \(175N\le840K+2800\).

## Consecuencias para el déficit

El conteo previo descuenta a lo sumo \(12F\) triples afectados por los \(F\) conjuntos parcialmente malos de cinco puntos. Así, \(4Q\le N+15540+2X+12F\). Además, \(12F\le B\) y \(20K\le B\). Las tres cotas se obtienen de
\[
5\Delta_{\max}-2(8Q-23310) = B/4,
\]
usando \(2W\le5\Delta\), al menos tres unidades de \(5\Delta-2W\) por conjunto parcial y el costo de cinco unidades por cada par de radio igual con unión no limpia. Sustituyendo se obtiene
\[
400Q\le 1555600+149B.
\]

Para \(D=12462\) y \(P\ge154\), el presupuesto fuerza \(H=0\) y \(B\le2812\). Se tiene \(Q+P=5091\) y \(B+596P=94596\), incompatibles con la nueva desigualdad. Esto da \(D\le12460\) por paridad y la cota previa. Para \(D=12460\) y \(P\ge156\) se tiene \(H=0\), \(B\le2812\), \(Q+P=5092\) y \(B+596P=95512\). La misma desigualdad excluye ese caso y da \(D\le12458\) en esa subrama.

El archivo [Erdos827Deficit.lean](Erdos827Deficit.lean) comprueba las desigualdades aritméticas, dadas las hipótesis de conteo anteriores.
