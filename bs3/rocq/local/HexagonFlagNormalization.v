From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
From HoTT.Homotopy Require Import Join.
Require Import EquatorPolygon.
Require FlagHexagonJoin FlagHexagonGeometry FlagSharedNormal MarkedPolygonReversal.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonFlagNormalization.
Local Definition draw_relabel {L C:Type} (j:Join Bool L <~> C) (f:L <~> L)
  (twice:forall t,f (f t)=t) (s:L) :
  ap (j oE equiv_functor_join (equiv_idmap : Bool <~> Bool) f)
    (jglue true (f s) @ (jglue false (f s))^) = ap j (jglue true s @ (jglue false s)^).
Proof.
  rewrite (ap_compose (functor_join idmap f) j). apply ap.
  rewrite ap_pp, ap_V, !functor_join_beta_jglue.
  exact (ap (fun t:L=>jglue true t @ (jglue false t)^) (twice s)).
Defined.
Section Flag.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base)
  (i:RotationTorsors.RotationTorsors.axes T) (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation V := (RotationTorsors.RotationTorsors.signs T i).
Local Notation P := (DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation C := (DiagonalCharts.RotatingDiagonal.equatorial_polygon T d).
Local Notation poles := (DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Notation opp := (PolygonTourSigns.PolygonTourSigns.hex_opposite T d).
Local Notation switch := (FlagHexagonGeometry.FlagHexagonGeometry.opposite_pole T d).
Local Notation j := (FlagHexagonJoin.FlagHexagonJoin.oriented_equator T i d).
Local Notation a := (HexagonMonodromy.HexagonMonodromy.equator_reversal T d).
Local Notation arc := (FlagHexagonJoin.FlagHexagonJoin.actual_arc T d).
Local Notation sub := (HexagonMonodromy.HexagonMonodromy.sub T (HexagonMonodromy.HexagonMonodromy.b T d)).

(** The labels on this model denote the minority sign of the medial
    face. The opposite oriented traversal passes through that face. *)
Definition diagonal_flag_equator : Join Bool P <~> C :=
  j oE equiv_functor_join (equiv_idmap : Bool <~> Bool) switch.
Definition south : a (diagonal_flag_equator (joinl true))=diagonal_flag_equator (joinl false) :=
  FlagHexagonJoin.FlagHexagonJoin.south T i d.
Definition halves (s:P) : arc s (diagonal_flag_equator (joinl true)) @ south =
  ap diagonal_flag_equator (jglue true (switch s) @ (jglue false (switch s))^).
Proof. exact (FlagHexagonJoin.FlagHexagonJoin.halves T i d s @
  (draw_relabel j switch (FlagHexagonGeometry.FlagHexagonGeometry.opposite_twice T d) s)^). Defined.

Definition antipode : a o diagonal_flag_equator ==
  diagonal_flag_equator o functor_join negb switch :=
  MarkedPolygonReversal.MarkedPolygonReversal.commutes (HexagonMonodromy.HexagonMonodromy.Z T d)
    diagonal_flag_equator switch (PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d) a arc south.
Definition antipode_at_normal : antipode (joinl true)=south :=
  MarkedPolygonReversal.MarkedPolygonReversal.commutes_north (HexagonMonodromy.HexagonMonodromy.Z T d)
    diagonal_flag_equator switch (PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d) a arc south.

Definition flagged_equator : Join Bool V <~> C :=
  diagonal_flag_equator oE equiv_functor_join (equiv_idmap : Bool <~> Bool) poles.
Definition positive_normal : flagged_equator (joinl true) = FlagSharedNormal.FlagSharedNormal.diagonal_normal T i d.
Proof. reflexivity. Defined.
Definition medial_vertex (u:V) :
  flagged_equator (joinr u)=sub (coeq (inr (FlagHexagonGeometry.FlagHexagonGeometry.marked_face T i d u))).
Proof. reflexivity. Defined.
End Flag.
End HexagonFlagNormalization.
