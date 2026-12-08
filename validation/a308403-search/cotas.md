# Cotas para el índice de la suma alternada de primos en A308403

Sea \(p_r\) el \(r\)-ésimo primo, con \(p_1=2\), y sea \(s_0=0\). Para \(k\ge 1\), definimos \(s_k=p_k-p_{k-1}+\cdots+(-1)^{k-1}p_1\). El paso R1.H2 de A308403 pide construir, para cada entero \(n>10000\), una representación \(n=6^i+3^j+s_k\) con \(i,j\ge 0\) y \(k\ge 1\).

## Cota exacta comprobable en Lean

Las identidades \(s_{k+1}=p_{k+1}-s_k\) y \(s_{k+2}=s_k+(p_{k+2}-p_{k+1})\) muestran que las dos subsucesiones de paridad fija son estrictamente crecientes. Para \(k\ge 1\), los primos \(p_{k+1},p_{k+2}\) son impares y su diferencia es al menos dos. Con \(s_1=2\) y \(s_2=1\) resulta \(s_k\ge k-1\) y \(s_k\ge 1\) para \(k\ge 1\). Toda representación satisface \(1\le k<n\) y \(6^i,3^j\le n-2\). Una búsqueda puede terminar cuando dos índices consecutivos superen \(n-2\), porque a partir de ellos ambas subsucesiones quedan fuera del rango. A308403Search.lean formula estas cotas con las definiciones del enunciado original.

## Cota asintótica incondicional

El teorema 3 de Goldston, Pintz y Yıldırım da una constante absoluta \(C\) tal que, para \(0<\eta<1\) fija y \(x\) suficientemente grande,

\[
\#\{r:p_r\le x,\ p_{r+1}-p_r\le\eta\log x\}\le C\eta\,\pi(x).
\]

Fijamos \(\eta>0\) con \(C\eta\le 1/8\) y aplicamos la estimación en \(x=p_k\). Al agrupar los términos de \(s_k\) en pares, quedan \(\lfloor k/2\rfloor\) diferencias consecutivas, con índices iniciales distintos y de una sola paridad. Para \(k\) impar queda además \(p_1=2\). A lo sumo \(k/8\) de esas diferencias son menores o iguales a \(\eta\log p_k\). Por tanto, para \(k\) suficientemente grande, al menos \(k/4\) exceden \(\eta\log p_k\), y

\[
\frac{\eta}{4} k\log p_k \le s_k \le p_k.
\]

La cota superior usa \(s_k+s_{k-1}=p_k\) y \(s_{k-1}\ge 0\). El teorema de los números primos \(p_k\sim k\log k\) implica \(s_k\asymp k\log k\), en cada paridad. Si \(n=6^i+3^j+s_k\), entonces \(s_k\le n-2\). Para \(k>\sqrt{n}\) se tiene \(\log k>\tfrac12\log n\), y la cota inferior da \(k=O(n/\log n)\). Si \(k\le\sqrt n\), el mismo orden superior vale directamente.

La cota analítica usa resultados externos a Lean. Reduce el rango de índices de toda representación eventual, mientras que la prueba formal da el criterio explícito aplicable a cada \(n\). La existencia de una representación para todo \(n>10000\) sigue abierta. OEIS registra una verificación computacional hasta \(10^{10}\).

- [Goldston, Pintz y Yıldırım, *Primes in Tuples IV*, teorema 3](https://real.mtak.hu/10064/1/pintz.pdf#page=10)
- [OEIS A308403 y comprobación numérica](https://oeis.org/A308403)
