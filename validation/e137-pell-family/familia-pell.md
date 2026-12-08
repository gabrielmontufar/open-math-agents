# Erdős 137. Una familia excluida para cuatro términos

Sea \(r=1705+2100t\), con \(t\ge0\), y supóngase que \(D=r(r+1)\) es libre de cuadrados. Ningún producto de cuatro enteros positivos consecutivos tiene parte libre de cuadrados \(D\). Infinitos valores de \(t\) satisfacen la condición. El primer ejemplo es \(D=2908730\).

## Reducción a la ecuación de Pell

Si \(a(a+1)(a+2)(a+3)=D V^2\) con \(a\ge1\), entonces \(C=a^2+3a+1\) satisface
\[
C^2-DV^2=1,\qquad 4C+5=(2a+3)^2.
\]
La solución positiva fundamental de \(x^2-Dy^2=1\) es \((A,2)=(2r+1,2)\). En efecto, \(A^2-4r(r+1)=1\), y la única coordenada positiva menor para \(y\) sería \(1\). Esto requeriría que \(D+1=r^2+r+1\) fuese un cuadrado, cuando \(r^2<D+1<(r+1)^2\) para \(r\ge1\).

Por la parametrización de Pell, \(C=T_j(A)\) para algún \(j\ge1\), con \(T_0(A)=1,\ T_1(A)=A\) y \(T_{j+2}(A)=2A T_{j+1}(A)-T_j(A)\). Aquí \(A=3411+4200t\), de modo que \(A\equiv0\bmod3\), \(A\equiv2\bmod7\) y \(A\equiv1\bmod5\). Esta última clase es disjunta de las clases \(2,3\bmod5\) tratadas en la nota 896286 de Left to Solve.

## Exclusión de los índices

Si \(j\) es impar, la sucesión módulo tres tiene período \(1,0,2,0\), de modo que \(C\equiv0\bmod3\). Esto exigiría que \(2\bmod3\) fuese un cuadrado.

Si \(j\equiv2\bmod4\), la sucesión módulo siete tiene período \(1,2,0,5,6,5,0,2\). En particular \(C\equiv0\bmod7\), lo que exigiría que \(5\bmod7\) fuese un cuadrado.

Si \(4\mid j\), sea \(s=T_{j/4}(A)\ge2\). Aplicar dos veces la identidad \(T_{2i}(A)=2T_i(A)^2-1\) da \(C=8s^4-8s^2+1\). Por tanto \(y^2=32s^4-32s^2+9\) para \(y=2a+3\). La sustitución
\[
X=8s^2-3,\qquad Y=4sy
\]
da un punto integral en \(Y^2=X^3+X^2-3X+9\). En el modelo de coeficientes \([0,1,0,-3,9]\), la tabla de Cremona registra las abscisas integrales \(-3,0,3,5,72\) bajo la etiqueta 768g1. La ficha LMFDB 768.f2 confirma el mismo modelo y las mismas abscisas. Se tiene \(X\ge29\) y \(X\equiv5\bmod8\), propiedades incompatibles con esas cinco abscisas. Esta exclusión usa la lista completa de abscisas, como en la nota 895907. [Registro de Cremona](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/intpts/intpts.00000-09999#L3680) · [Ficha LMFDB](https://www.lmfdb.org/EllipticCurve/Q/768/f/2)

## Infinitud de la familia

Como \(\gcd(r,r+1)=1\), basta que ambos sean libres de cuadrados. Las congruencias \(r\equiv1\bmod4\), \(r\equiv1\bmod3\), \(r\equiv5\bmod25\) y \(r\equiv4\bmod7\) excluyen los cuadrados de \(2,3,5,7\) de ambos números. Para cada primo \(p\ge11\), a lo sumo dos clases de \(t\bmod p^2\) hacen que \(p^2\) divida \(r\) o \(r+1\).

Para \(0\le t<M\), se cumple \(r+1<2100M\). El número de valores descartados es a lo sumo
\[
2M\sum_{j\ge11}j^{-2}+2\sqrt{2100M}\le M/5+2\sqrt{2100M}.
\]
Para \(M\ge100000\), sobreviven al menos \(M/2\) valores de \(t\). Los correspondientes \(D=r(r+1)\) son estrictamente crecientes y satisfacen la exclusión.

[Erdos137PellFamily.lean](Erdos137PellFamily.lean) verifica las congruencias, el cambio de variables y la incompatibilidad con las abscisas de la tabla. La infinitud se deduce del conteo anterior. El problema original permite cualquier longitud a partir de tres y sigue abierto.
