Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Spaces Require Import Finite.
Require Import TorsorCoordinates TorsorInduction DiagonalCharts EquatorPolygon.
Require FlagSharedNormal FlagMeridian PolygonTourSigns DiagonalPolygonPeriod.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagHexagonGeometry.
Module W := PolygonTurns.PolygonTurns.
Module F := FlagIncidence.FlagIncidence.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Existing Instance W.D.finite_poles.
Local Existing Instance W.D.finite_axes.
Local Definition normal_color (p:W.D.oriented) (i:W.OA.axis) :
  W.D.choose (fst p) (FlagNormal.FlagNormal.component (fst p) i (W.hex_axis p i))=W.opposite p.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. destruct p as [d [|]];
  W.OA.enumerate_by W.M.all_diag_sound d; W.OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) i; reflexivity.
Qed.
Section Flag.
Context `{Univalence} (T:W.R.base) (i:W.R.axes T) (d:W.M.diagonals T).
Local Notation L := (W.R.signs T).
Local Notation P := (W.D.poles T d).
Local Notation C := (hex_corners (W.D.others_exist T) L (W.D.side_at T d)).
Local Notation E := (hex_sides (W.D.axes_inhabited T) L (W.D.side_at T d)).
Local Notation side := (W.D.side_at T d).
Local Notation poles := (W.D.orientation_at_vertex T d i).
Local Notation opp := (PolygonTourSigns.PolygonTourSigns.hex_opposite T d).
Local Notation normal := (FlagNormal.FlagNormal.normal_sign T i d).
Local Notation x := (((i;normal);FlagSharedNormal.FlagSharedNormal.normal_is_mixed T i d):C).
Definition opposite_twice (s:P) : opp (opp s)=s.
Proof. apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t.
  change (W.opposite (W.opposite (s.1.1 t))=s.1.1 t).
  destruct (s.1.1 t) as [v [|]]; reflexivity.
Defined.
Definition opposite_pole : P <~> P := equiv_adjointify opp opp opposite_twice opposite_twice.
Definition sign_at_normal (s:P) : snd (DiagonalPolygonPeriod.DiagonalPolygonPeriod.corner_key T d s x)=opp s.
Proof. apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t.
  change (W.D.choose (d.1 t) (FlagNormal.FlagNormal.component (d.1 t) (i.1 t) (W.hex_axis (s.1.1 t) (i.1 t)))=W.opposite (s.1.1 t)).
  rewrite <- (ap (fun z:W.M.diagonals T=>z.1 t) s.2). apply normal_color.
Defined.
Local Notation fwd s := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.forward T d s).
Local Notation back s := (DiagonalPolygonPeriod.DiagonalPolygonPeriod.finish T d s).
Definition midpoint_face (s:P) : E := fwd s (back s (fwd s x)).
Definition midpoint_key (s:P) : DiagonalPolygonPeriod.DiagonalPolygonPeriod.side_key T d s (midpoint_face s)=(i,opp s).
Proof.
  refine (DiagonalPolygonPeriod.DiagonalPolygonPeriod.forward_key T d s _ @ ap (DiagonalPolygonPeriod.DiagonalPolygonPeriod.up T d s) (DiagonalPolygonPeriod.DiagonalPolygonPeriod.advance_corner T d s x) @ _).
  apply path_prod.
  - exact (W.cycle_three T s.1 i).
  - exact (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite_twice T d s _ @ sign_at_normal s).
Defined.
Local Notation value := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.face_at T d).
Local Notation minority s := (DiagonalPolygonOrientation.DiagonalPolygonOrientation.minority_axis T d s).
Local Notation neg := (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i).
Local Definition minority_axis (s:P) : minority s (midpoint_face s)=i :=
  ap fst (midpoint_key s).
Local Definition at_axis (s:P) : value (midpoint_face s).1 i=opp s :=
  (ap (value (midpoint_face s).1) (minority_axis s))^ @ ap snd (midpoint_key s).
Local Definition elsewhere (s:P) (j:W.R.axes T) (h:j<>i) : value (midpoint_face s).1 j=s.
Proof.
  apply (DiagonalPolygonOrientation.DiagonalPolygonOrientation.two_away T d s (opp s)).
  - intro p. apply ((DiagonalPolygonOrientation.DiagonalPolygonOrientation.unique_color T d s (midpoint_face s)).2 j (fun q=>h (q @ minority_axis s))).
    exact (p @ (ap snd (midpoint_key s))^).
  - exact (fun q=>PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d s q^).
Defined.
Definition poles_negate (u:L i) : poles (neg u)=opp (poles u).
Proof.
  exact (DiagonalPolygonPeriod.DiagonalPolygonPeriod.sign_flip_rule T d (poles u) i u @
    (DiagonalPolygonPeriod.DiagonalPolygonPeriod.opposite_spec T d (poles u) (poles u) (opp (poles u))
      (fun q=>PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d _ q^))^).
Defined.
Local Definition face_color (u:L i) (j:W.R.axes T) :
  side j (F.face_section T d u.1 j)=poles u.
Proof. apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t.
  apply FlagSharedNormal.FlagSharedNormal.choose_face.
Defined.
(** Identify the actual medial face assignment at every coordinate, including
    the same minority sign used by the coordinate-axis model. *)
Definition marked_face (u:L i) : E := midpoint_face (opp (poles u)).
Definition marked_face_values (u:L i) :
  (marked_face u).1 = FlagMeridian.FlagMeridian.mixed_face T i d u (neg u).
Proof.
  set (s:=opp (poles u)).
  apply path_forall. intro j. destruct (@decidablepaths_finite _ _ (W.D.finite_axes T) j i) as [p|p].
  - destruct p^. refine (_ @ (FlagMeridian.FlagMeridian.on_axis T i d u (neg u))^).
    apply (equiv_inj poles). exact (at_axis s @ opposite_twice (poles u)).
  - refine (_ @ (FlagMeridian.FlagMeridian.off_axis T i d u (neg u) (j;p))^).
    apply (equiv_inj (W.D.orientation_at_vertex T d j)).
    exact (elsewhere s j p @ (poles_negate u)^ @ (face_color (neg u) j)^).
Defined.
End Flag.
End FlagHexagonGeometry.
