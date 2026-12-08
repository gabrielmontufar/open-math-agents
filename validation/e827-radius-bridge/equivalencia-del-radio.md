# Erdős 827. Equivalencia entre las dos formulaciones del radio

El conteo de la nota 1821897 usa la clasificación de seis puntos completos. Este archivo transporta esa clasificación entre la formulación métrica de Formal Conjectures y las coordenadas de la prueba de Principia.

## De la distancia al radio al cuadrado

La aplicación que toma las dos coordenadas identifica el plano euclidiano de Lean con los pares de reales. El cuadrado de la distancia euclidiana coincide con la suma de los cuadrados de las diferencias de las coordenadas. Para un radio \(r\ge0\), la condición \(\operatorname{dist}(p,o)=r\) equivale a \(\operatorname{sqdist}(o,p)=r^2\). En sentido inverso, un radio al cuadrado \(\rho\) con un centro testigo es no negativo. Su raíz cuadrada es un radio para el mismo centro.

El lema sobre familias usa una sola \(\sqrt{\rho}\) para todas las ternas que comparten el radio al cuadrado. En particular, preserva el radio común de los ocho triángulos transversales de un conjunto octaédrico.

## Cuatro puntos y posición general

En una enumeración inyectiva de cuatro puntos, cada subconjunto de tres se obtiene omitiendo un índice único. Así, `HasDistinctCircumradii` para el conjunto de cuatro equivale a `FourDistinct` para sus cuatro coordenadas. Aplicar esa equivalencia a cada subconjunto de cuatro transfiere la hipótesis que usa `octahedralHypothesis`.

El área orientada nula implica colinealidad. Para tres puntos no colineales, el centro equidistante se obtiene resolviendo dos ecuaciones lineales en las coordenadas. Si \(o\) es ese centro, el determinante de cuatro puntos verifica
\[
\operatorname{det4}(a,b,c,d)=
  \big(\operatorname{sqdist}(o,a)-\operatorname{sqdist}(o,d)\big)
  \operatorname{cross}(a,b,c).
\]
El factor \(\operatorname{cross}(a,b,c)\) es distinto de cero. Por tanto, el determinante se anula exactamente cuando los cuatro puntos pertenecen a un círculo común. Esto transfiere al enunciado de Principia el predicado `InGeneralPosition` de Formal Conjectures, que exige que ninguna terna sea colineal y que ninguna cuaterna sea concíclica.

## Resultado de la equivalencia

El teorema `classify_metric_complete_six` recibe las dos declaraciones externas `octahedralHypothesis` y `central_six_of_octahedral`. Dado un conjunto completo de seis puntos en posición general, devuelve un centro de simetría en el plano euclidiano y una partición en tres pares cuyos ocho triángulos transversales tienen un radio común en el sentido exacto de `Erdos827.OnCircleOfRadius`.

El teorema `metric_octahedral_witnesses` toma esa partición y aplica el conteo del certificado de la nota 1821897. Devuelve doce pares distintos. En cada par los triángulos tienen tres puntos, comparten uno, su unión tiene cinco y ambos satisfacen la definición métrica exacta con el radio común. La posición sin ternas colineales excluye, además, las progresiones de tres puntos que impedirían aplicar el lema de unicidad de la extensión.

La comprobación extrae las definiciones de ambas fuentes fijadas. El objeto Git del enunciado métrico es `d584be1ac4aba727d5bca08c2136e30c3f60a3ef` y el SHA-256 del archivo de Principia es `131d8da3426838ca717991bf642551ee8fa5e2656c4952fb1babf050bd175c1b`. El certificado verifica la equivalencia y usa la clasificación externa como hipótesis. La demostración Lean completa de \(n(5)\le37\) sigue pendiente.

- [Definición métrica fijada de Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/827.lean)
- [Definiciones fijadas de posición general](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Geometry/Euclidean.lean)
- [Código de la clasificación de Principia](https://computoergosum.com/en/principia/lean/principia-src.tar.gz)
- [Auditoría de axiomas publicada por Principia](https://computoergosum.com/en/principia/lean/axioms-principia.txt)
