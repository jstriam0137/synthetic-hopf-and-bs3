From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Universes Require Import BAut.
Require Import ChartMonodromy EquatorSignChange PolygonSemicircles PolygonPolarChart PolygonTourTransport PolarAssembly.
Require HexagonMonodromy HexagonSemicircles DiagonalPolarMonodromy.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonPolarAssembly.
Module S := HexagonSemicircles.HexagonSemicircles.
Module K := HexagonMonodromy.HexagonMonodromy.
Module P := DiagonalPolarMonodromy.DiagonalPolarMonodromy.
Module D := P.D.
Module W := P.W.
Module R := P.R.
Section Diagonal.
Context `{Univalence} (T:R.base)(d:D.M.diagonals T).
Local Definition Z : BAut@{Set _} Bool := K.Z T d.
Local Definition equator : Set := D.equatorial_polygon T d.
Local Definition sub : S.graph T d <~> equator := K.sub T (K.b T d).
Local Definition a : equator -> equator := K.equator_reversal T d.
Local Definition rev := S.reversal T d.
Local Definition walk := S.signed_walk T d.
Local Definition subdivision (x:S.graph T d) : sub (rev x)=a(sub x) :=
  (subdivision_flip (K.source T) (K.target T) (K.sub T) (K.b T d) (K.q T d) x)^.
Definition signed_arc := subdivided_walk Z sub rev a subdivision walk.
Definition certificate := merely {x:S.graph T d & {b:Bool<~>Z &
  IsEquiv (Circle_rec (S.graph T d) x (walk (b true) x @ (walk (b false) x)^))}}.
Definition diagonal_polar_chart (tour:certificate) : polar_chart (W.sphere T) (W.reflection T) :=
  signed_tour_chart Z equator (W.sphere T) a (W.reflection T) (P.sphere_equivalence T d)
    (P.equivariant T d) signed_arc (transfer_tour Z sub rev a subdivision walk tour).
End Diagonal.
End HexagonPolarAssembly.
