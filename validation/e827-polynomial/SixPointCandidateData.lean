module

public import SixPointCandidates

@[expose] public section

namespace RichHyperbola

def sixPointTiePatterns : List (List Nat) := [
  [0, 1, 0, 3, 0, 4],
  [0, 1, 0, 4, 0, 4],
  [0, 1, 2, 4, 0, 3],
  [0, 1, 2, 4, 0, 4],
  [0, 1, 2, 5, 0, 4],
  [0, 5, 0, 3, 4, 1],
  [0, 5, 0, 4, 0, 4],
  [0, 5, 0, 5, 0, 4],
  [0, 5, 1, 3, 4, 1],
  [0, 5, 1, 3, 4, 3],
  [0, 5, 1, 4, 0, 3],
  [0, 5, 1, 4, 0, 4],
  [0, 5, 1, 5, 0, 3],
  [0, 5, 1, 5, 0, 4],
  [0, 5, 1, 5, 4, 1],
  [0, 5, 1, 5, 4, 3],
  [0, 5, 2, 5, 4, 3],
  [1, 5, 0, 3, 4, 1],
  [1, 5, 0, 3, 4, 5],
  [1, 5, 0, 4, 0, 4],
  [1, 5, 0, 4, 0, 5],
  [1, 5, 0, 5, 0, 4],
  [1, 5, 0, 5, 0, 5],
  [1, 5, 1, 3, 4, 1],
  [1, 5, 1, 3, 4, 3],
  [1, 5, 1, 3, 4, 5],
  [1, 5, 1, 4, 0, 3],
  [1, 5, 1, 4, 0, 4],
  [1, 5, 1, 4, 0, 5],
  [1, 5, 1, 5, 0, 3],
  [1, 5, 1, 5, 0, 4],
  [1, 5, 1, 5, 0, 5],
  [1, 5, 1, 5, 4, 1],
  [1, 5, 1, 5, 4, 3],
  [1, 5, 1, 5, 4, 5],
  [1, 5, 2, 5, 4, 3],
  [1, 5, 2, 5, 4, 5],
  [2, 1, 0, 3, 0, 4],
  [2, 1, 0, 3, 0, 5],
  [2, 1, 0, 4, 0, 4],
  [2, 1, 0, 4, 0, 5],
  [2, 1, 2, 4, 0, 4],
  [2, 1, 2, 4, 0, 5],
  [2, 5, 0, 4, 0, 4],
  [2, 5, 0, 4, 0, 5],
  [2, 5, 1, 3, 4, 1],
  [2, 5, 1, 3, 4, 5],
  [2, 5, 1, 4, 0, 3],
  [2, 5, 1, 4, 0, 4],
  [2, 5, 1, 4, 0, 5],
  [4, 1, 0, 4, 0, 4],
  [4, 1, 0, 4, 0, 5],
  [4, 1, 2, 4, 0, 3],
  [4, 1, 2, 4, 0, 4],
  [4, 1, 2, 4, 0, 5],
  [4, 1, 2, 5, 0, 4],
  [4, 1, 2, 5, 0, 5]
]

def sixPointRoot0 : SixPointSearch :=
  (.split
    (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, false⟩])
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 18, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 0)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 1)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 66 [⟨66, 18, true⟩, ⟨18, 12, false⟩, ⟨12, 66, false⟩]))
      (.cycle 66 [⟨66, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 66, false⟩])
      (.split
        (.split
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 2)
            (.candidate 3)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 33 [⟨33, 123, true⟩, ⟨123, 75, false⟩, ⟨75, 33, false⟩])
            (.candidate 4)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩])))
      (.split
        (.split
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 67 [⟨67, 68, true⟩, ⟨68, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 67, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 67 [⟨67, 68, true⟩, ⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 67, false⟩]))
      (.split
        (.cycle 66 [⟨66, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 66, false⟩])
        (.cycle 25 [⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 25, true⟩])
        (.split
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 68 [⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 68, false⟩])))
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.cycle 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩, ⟨18, 12, false⟩]))
      (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, false⟩])
      (.cycle 66 [⟨66, 67, true⟩, ⟨67, 19, false⟩, ⟨19, 66, false⟩])
      (.split
        (.split
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 12, true⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩]))
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 25, true⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.cycle 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.cycle 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩])))
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 19, true⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 19, true⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 18, true⟩, ⟨18, 12, false⟩]))
      (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 12, false⟩])
      (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 19, false⟩])
      (.cycle 33 [⟨33, 67, true⟩, ⟨67, 33, false⟩])
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 25, true⟩]))
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 18, false⟩])
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 26, false⟩, ⟨26, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.split
            (.candidate 5)
            (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, true⟩, ⟨12, 18, false⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩]))
        (.split
          (.split
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 6)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 7)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 75 [⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 75, false⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩])))
      (.split
        (.cycle 67 [⟨67, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 67, false⟩])
        (.cycle 25 [⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 67, false⟩, ⟨67, 25, true⟩])
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 26, false⟩, ⟨26, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 26, false⟩, ⟨26, 74, false⟩])
          (.split
            (.candidate 8)
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, false⟩, ⟨123, 68, false⟩, ⟨68, 26, false⟩])
            (.candidate 9)
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩]))
        (.split
          (.split
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 10)
            (.candidate 11)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 12)
            (.candidate 13)
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 19 [⟨19, 26, true⟩, ⟨26, 123, true⟩, ⟨123, 19, false⟩])
          (.cycle 26 [⟨26, 123, true⟩, ⟨123, 26, false⟩])
          (.split
            (.candidate 14)
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, false⟩, ⟨123, 68, false⟩, ⟨68, 26, false⟩])
            (.candidate 15)
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩])))
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩]))
        (.split
          (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.split
            (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, true⟩, ⟨19, 67, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 12, true⟩])
            (.candidate 16)
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.cycle 82 [⟨82, 124, true⟩, ⟨124, 82, false⟩]))
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 11, true⟩, ⟨11, 17, false⟩])))
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩])
      (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, false⟩])))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sixPointRoot0_checked :
    checkSixPointSearch sixPointTiePatterns sixPointRoot0 [0] (tie 0 1 2 3 4) = true := by
  decide +kernel

def sixPointRoot1 : SixPointSearch :=
  (.split
    (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, false⟩])
    (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, false⟩])
    (.cycle 11 [⟨11, 12, true⟩, ⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 11, false⟩])
    (.cycle 11 [⟨11, 12, true⟩, ⟨12, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 11, false⟩])
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 18, false⟩])
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 26, false⟩, ⟨26, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.split
            (.candidate 17)
            (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, true⟩, ⟨12, 18, false⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.candidate 18))
          (.cycle 33 [⟨33, 124, true⟩, ⟨124, 33, false⟩]))
        (.split
          (.split
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 19)
            (.candidate 20))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 124, true⟩, ⟨124, 33, false⟩, ⟨33, 74, false⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 21)
            (.candidate 22))
          (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 75 [⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 75, false⟩])
          (.cycle 75 [⟨75, 124, true⟩, ⟨124, 33, false⟩, ⟨33, 75, false⟩])))
      (.split
        (.cycle 67 [⟨67, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 67, false⟩])
        (.cycle 25 [⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 67, false⟩, ⟨67, 25, true⟩])
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 26, false⟩, ⟨26, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 26, false⟩, ⟨26, 74, false⟩])
          (.split
            (.candidate 23)
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, false⟩, ⟨123, 68, false⟩, ⟨68, 26, false⟩])
            (.candidate 24)
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.candidate 25))
          (.cycle 33 [⟨33, 124, true⟩, ⟨124, 33, false⟩]))
        (.split
          (.split
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 26)
            (.candidate 27)
            (.candidate 28))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 124, true⟩, ⟨124, 33, false⟩, ⟨33, 74, false⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 29)
            (.candidate 30)
            (.candidate 31))
          (.cycle 19 [⟨19, 26, true⟩, ⟨26, 123, true⟩, ⟨123, 19, false⟩])
          (.cycle 26 [⟨26, 123, true⟩, ⟨123, 26, false⟩])
          (.split
            (.candidate 32)
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, false⟩, ⟨123, 68, false⟩, ⟨68, 26, false⟩])
            (.candidate 33)
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.candidate 34))
          (.cycle 75 [⟨75, 124, true⟩, ⟨124, 33, false⟩, ⟨33, 75, false⟩])))
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 124, true⟩, ⟨124, 33, false⟩, ⟨33, 74, false⟩]))
        (.split
          (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.split
            (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, true⟩, ⟨19, 67, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 12, true⟩])
            (.candidate 35)
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.candidate 36))
          (.cycle 75 [⟨75, 124, true⟩, ⟨124, 33, false⟩, ⟨33, 75, false⟩])))
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩])
      (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, false⟩])))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sixPointRoot1_checked :
    checkSixPointSearch sixPointTiePatterns sixPointRoot1 [1] (tie 1 0 2 3 4) = true := by
  decide +kernel

def sixPointRoot2 : SixPointSearch :=
  (.split
    (.split
      (.cycle 17 [⟨17, 18, true⟩, ⟨18, 12, false⟩, ⟨12, 17, false⟩])
      (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 17, false⟩])
      (.split
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 17, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 17 [⟨17, 18, true⟩, ⟨18, 12, true⟩, ⟨12, 17, false⟩])
            (.cycle 82 [⟨82, 123, true⟩, ⟨123, 82, false⟩])
            (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, true⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.cycle 33 [⟨33, 75, true⟩, ⟨75, 33, false⟩]))
      (.split
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 17, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 67 [⟨67, 68, true⟩, ⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 67, false⟩]))
      (.split
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 17, false⟩])
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 17, false⟩])
        (.split
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.cycle 68 [⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 68, false⟩])))
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 18, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 37)
            (.candidate 38))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 33 [⟨33, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 39)
            (.candidate 40))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 33 [⟨33, 75, true⟩, ⟨75, 33, false⟩]))
      (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 18 [⟨18, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
            (.candidate 41)
            (.candidate 42))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 33 [⟨33, 75, true⟩, ⟨75, 33, false⟩]))
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 67 [⟨67, 68, true⟩, ⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 67, false⟩]))
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
        (.split
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 18, false⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 68 [⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 68, false⟩])))
    (.cycle 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, false⟩])
    (.cycle 18 [⟨18, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 18, false⟩])
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 18, false⟩])
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 26, false⟩, ⟨26, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 33 [⟨33, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 18, false⟩, ⟨18, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 43)
            (.candidate 44))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 18, false⟩, ⟨18, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 33 [⟨33, 75, true⟩, ⟨75, 33, false⟩]))
      (.split
        (.cycle 67 [⟨67, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 67, false⟩])
        (.cycle 25 [⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 67, false⟩, ⟨67, 25, true⟩])
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 26, false⟩, ⟨26, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 26, false⟩, ⟨26, 74, false⟩])
          (.split
            (.candidate 45)
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, false⟩, ⟨123, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 33 [⟨33, 75, true⟩, ⟨75, 123, false⟩, ⟨123, 33, false⟩])
            (.cycle 33 [⟨33, 82, true⟩, ⟨82, 123, false⟩, ⟨123, 33, false⟩])
            (.candidate 46))
          (.cycle 11 [⟨11, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 68, false⟩, ⟨68, 26, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 47)
            (.candidate 48)
            (.candidate 49))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 33 [⟨33, 75, true⟩, ⟨75, 33, false⟩]))
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, true⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.cycle 67 [⟨67, 25, true⟩, ⟨25, 19, false⟩, ⟨19, 67, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 18, true⟩, ⟨18, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 33 [⟨33, 75, true⟩, ⟨75, 33, false⟩]))
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, true⟩])
      (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 26, false⟩])))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sixPointRoot2_checked :
    checkSixPointSearch sixPointTiePatterns sixPointRoot2 [2] (tie 2 0 1 3 4) = true := by
  decide +kernel

def sixPointRoot3 : SixPointSearch :=
  (.split
    (.split
      (.cycle 17 [⟨17, 18, true⟩, ⟨18, 12, false⟩, ⟨12, 17, false⟩])
      (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 17, false⟩])
      (.split
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 17, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.cycle 66 [⟨66, 67, true⟩, ⟨67, 19, false⟩, ⟨19, 25, false⟩, ⟨25, 66, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 18, true⟩]))
      (.split
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 17, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 18, true⟩]))
      (.cycle 33 [⟨33, 68, true⟩, ⟨68, 33, false⟩]))
    (.split
      (.cycle 18 [⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 12, false⟩, ⟨12, 18, false⟩])
      (.cycle 66 [⟨66, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 66, false⟩])
      (.split
        (.split
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 33 [⟨33, 68, true⟩, ⟨68, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 66, false⟩, ⟨66, 12, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 18, true⟩]))
      (.split
        (.split
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 67 [⟨67, 68, true⟩, ⟨68, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 67, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 66, false⟩, ⟨66, 18, true⟩]))
      (.cycle 33 [⟨33, 68, true⟩, ⟨68, 33, false⟩]))
    (.split
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 25, false⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.cycle 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩, ⟨18, 12, false⟩]))
      (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, false⟩])
      (.cycle 66 [⟨66, 67, true⟩, ⟨67, 19, false⟩, ⟨19, 66, false⟩])
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 25, false⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 19 [⟨19, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 19, true⟩])
        (.cycle 67 [⟨67, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 67, false⟩])
        (.cycle 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩]))
      (.cycle 33 [⟨33, 68, true⟩, ⟨68, 33, false⟩]))
    (.cycle 25 [⟨25, 26, true⟩, ⟨26, 66, false⟩, ⟨66, 25, false⟩])
    (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, true⟩, ⟨68, 26, false⟩]))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sixPointRoot3_checked :
    checkSixPointSearch sixPointTiePatterns sixPointRoot3 [3] (tie 3 0 1 2 4) = true := by
  decide +kernel

def sixPointRoot4 : SixPointSearch :=
  (.split
    (.split
      (.cycle 17 [⟨17, 18, true⟩, ⟨18, 12, false⟩, ⟨12, 17, false⟩])
      (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 17, false⟩])
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, false⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 17 [⟨17, 18, true⟩, ⟨18, 12, true⟩, ⟨12, 17, false⟩])
            (.cycle 82 [⟨82, 123, true⟩, ⟨123, 82, false⟩])
            (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, true⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 17 [⟨17, 18, true⟩, ⟨18, 12, true⟩, ⟨12, 17, false⟩])
            (.cycle 82 [⟨82, 123, true⟩, ⟨123, 82, false⟩])
            (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 11, true⟩]))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩])))
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, false⟩])
      (.split
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 17, false⟩])
        (.cycle 17 [⟨17, 18, true⟩, ⟨18, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 17, false⟩])
        (.split
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 17 [⟨17, 18, true⟩, ⟨18, 67, true⟩, ⟨67, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 17 [⟨17, 66, true⟩, ⟨66, 12, true⟩, ⟨12, 17, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 17, false⟩, ⟨17, 66, true⟩, ⟨66, 11, true⟩]))
        (.cycle 68 [⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 68, false⟩])))
    (.split
      (.split
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 12, false⟩, ⟨12, 18, false⟩])
        (.cycle 18 [⟨18, 25, true⟩, ⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 18, false⟩])
        (.split
          (.cycle 26 [⟨26, 68, true⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 25, true⟩, ⟨25, 67, false⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 75 [⟨75, 123, true⟩, ⟨123, 75, false⟩])
            (.candidate 50)
            (.candidate 51))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 18 [⟨18, 25, true⟩, ⟨25, 67, false⟩, ⟨67, 12, true⟩, ⟨12, 18, false⟩])
          (.cycle 74 [⟨74, 75, true⟩, ⟨75, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 66 [⟨66, 18, true⟩, ⟨18, 12, false⟩, ⟨12, 66, false⟩]))
      (.cycle 66 [⟨66, 67, true⟩, ⟨67, 12, false⟩, ⟨12, 66, false⟩])
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 25, false⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 74, true⟩, ⟨74, 26, false⟩])
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.candidate 52)
            (.candidate 53)
            (.candidate 54))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.split
            (.cycle 68 [⟨68, 74, true⟩, ⟨74, 68, false⟩])
            (.cycle 12 [⟨12, 19, true⟩, ⟨19, 25, false⟩, ⟨25, 12, true⟩])
            (.cycle 33 [⟨33, 123, true⟩, ⟨123, 75, false⟩, ⟨75, 33, false⟩])
            (.candidate 55)
            (.candidate 56))
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, true⟩, ⟨74, 12, true⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 67, false⟩, ⟨67, 12, true⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩])))
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, false⟩])
      (.split
        (.cycle 66 [⟨66, 67, true⟩, ⟨67, 25, false⟩, ⟨25, 12, false⟩, ⟨12, 66, false⟩])
        (.cycle 25 [⟨25, 74, true⟩, ⟨74, 12, false⟩, ⟨12, 66, false⟩, ⟨66, 25, true⟩])
        (.split
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 68, false⟩, ⟨68, 74, true⟩, ⟨74, 26, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 26, true⟩, ⟨26, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 33 [⟨33, 123, true⟩, ⟨123, 33, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.split
          (.cycle 68 [⟨68, 74, true⟩, ⟨74, 33, false⟩, ⟨33, 68, false⟩])
          (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, false⟩, ⟨74, 12, true⟩])
          (.cycle 26 [⟨26, 33, true⟩, ⟨33, 123, true⟩, ⟨123, 26, false⟩])
          (.cycle 74 [⟨74, 123, true⟩, ⟨123, 33, false⟩, ⟨33, 74, false⟩])
          (.cycle 11 [⟨11, 12, true⟩, ⟨12, 66, false⟩, ⟨66, 11, true⟩]))
        (.cycle 68 [⟨68, 75, true⟩, ⟨75, 33, false⟩, ⟨33, 68, false⟩])))
    (.split
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 25, false⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.cycle 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩, ⟨18, 12, false⟩]))
      (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 67, true⟩, ⟨67, 12, false⟩])
      (.cycle 66 [⟨66, 67, true⟩, ⟨67, 19, false⟩, ⟨19, 66, false⟩])
      (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, false⟩, ⟨67, 25, false⟩])
      (.split
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 25, true⟩, ⟨25, 12, false⟩])
        (.cycle 12 [⟨12, 19, true⟩, ⟨19, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 12, false⟩])
        (.cycle 26 [⟨26, 33, true⟩, ⟨33, 74, true⟩, ⟨74, 26, false⟩])
        (.cycle 33 [⟨33, 74, true⟩, ⟨74, 33, false⟩])
        (.cycle 18 [⟨18, 19, true⟩, ⟨19, 66, false⟩, ⟨66, 18, true⟩])))
    (.cycle 25 [⟨25, 26, true⟩, ⟨26, 33, true⟩, ⟨33, 67, true⟩, ⟨67, 25, false⟩])
    (.cycle 26 [⟨26, 68, true⟩, ⟨68, 26, false⟩]))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sixPointRoot4_checked :
    checkSixPointSearch sixPointTiePatterns sixPointRoot4 [4] (tie 4 0 1 2 3) = true := by
  decide +kernel


def sixPointSearch : SixPointSearch :=
  .split sixPointRoot0 sixPointRoot1 sixPointRoot2 sixPointRoot3 sixPointRoot4

theorem sixPointSearch_checked : checkSixPointSearch sixPointTiePatterns sixPointSearch [] [] = true := by
  exact checkSixPointSearch_root sixPointRoot0_checked sixPointRoot1_checked sixPointRoot2_checked
    sixPointRoot3_checked sixPointRoot4_checked

theorem sixPointTiePatterns_count : sixPointTiePatterns.length = 57 := by decide +kernel

theorem sixPointTiePatterns_exhaustive {α : Type} {lt : α → α → Prop} {v : Nat → α}
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (irrefl : ∀ x, ¬lt x x)
    (hdom : obeys lt v dominates) (hcross : crossing lt v)
    (hnot : ∀ s ∈ sixFives, ¬ Rainbow v s) :
    ∃ apices ∈ sixPointTiePatterns, follows lt v (candidateEdges apices) :=
  six_point_search_exhaustive sixPointSearch_checked trans irrefl hdom hcross hnot

#print axioms sixPointTiePatterns_count
#print axioms sixPointTiePatterns_exhaustive

end RichHyperbola
