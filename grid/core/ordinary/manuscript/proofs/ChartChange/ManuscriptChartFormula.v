(** The comparison used in ClutchingChartChange, now between varying chart
    domains.  We keep its actual pointwise proof as the multiplication field. *)
From HoTT Require Import Basics Types Pointed HFiber Homotopy.Suspension Homotopy.HSpace.Core Spaces.Spheres.
Require Import ChartChange.ChartTransport ChartChange.SphericalChartRecovery ChartChange.ChartChangeClient.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section Formula.
  Context (I X Y : pType) (a : X <~>* Y) (m : I -> Y -> Y) (n : I -> X -> X)
    (raw : forall i z, a (n i z) = m i (a z)).
  Local Notation e := (point I).
  Local Notation L := (m e).
  Local Notation R := (fun i => m i (point Y)).
  Local Notation L' := (n e).
  Local Notation R' := (fun i => n i (point X)).
  Context (el : IsEquiv L) (er : IsEquiv R) (el' : IsEquiv L') (er' : IsEquiv R').
  Local Existing Instances el er el' er'.
  Definition chart_right_square i := raw i (point X) @ ap (m i) (point_eq a).
  Definition chart_left_inverse x : a ((L')^-1 x) = L^-1 (a x) :=
    moveL_equiv_V (a x) _ ((raw e ((L')^-1 x))^ @ ap a (eisretr L' x)).
  Definition chart_right_inverse x : (R')^-1 x = R^-1 (a x) :=
    moveL_equiv_V (a x) _ ((chart_right_square ((R')^-1 x))^ @ ap a (eisretr R' x)).
  Definition manuscript_comparison (x y : X) :
    a (@hspace_op X (orbit_hspace I X n el' er') x y) =
    @hspace_op Y (orbit_hspace I Y m el er) (a x) (a y) :=
    chart_left_inverse _ @ ap L^-1 (raw _ y @
      ap (fun t => m t (a y)) (chart_right_inverse (L' x) @ ap R^-1 (raw e x))).
End Formula.

Definition moveL_retraction {A B} (f : A <~> B) (x : B) :
  moveL_equiv_V (f:=f) x (f^-1 x) (eisretr f x) = 1.
Proof.
  unfold moveL_equiv_V.
  exact (ap (fun p => (eissect f (f^-1 x))^ @ p) (eisadj (f^-1)%equiv x)^ @ concat_Vp _).
Defined.

Definition manuscript_comparison_identity (I X : pType) (m : I -> X -> X)
  (l : IsEquiv (m (point I))) (r : IsEquiv (fun i => m i (point X))) (x y : X) :
  manuscript_comparison I X X pequiv_pmap_idmap m m (fun _ _ => 1) l r l r x y = 1.
Proof.
  unfold manuscript_comparison, chart_left_inverse, chart_right_inverse, chart_right_square.
  pose (L := Build_Equiv _ _ _ l). pose (R := Build_Equiv _ _ _ r).
  pose (w := m (R^-1 (L x)) y).
  change (moveL_equiv_V (f:=L) w (L^-1 w) (1 @ ap idmap (eisretr L w))
    @ ap L^-1 (1 @ ap (fun t => m t y) (moveL_equiv_V (f:=R) (L x) (R^-1 (L x))
      (1 @ ap idmap (eisretr R (L x))) @ 1)) = 1).
  repeat rewrite ap_idmap. repeat rewrite concat_1p.
  rewrite (moveL_retraction (Build_Equiv _ _ _ l)), (moveL_retraction (Build_Equiv _ _ _ r)).
  reflexivity.
Defined.

Definition explicit_unit_laws `{Univalence} (I X Y : pType) (a : X <~>* Y)
  (m : I -> Y -> Y) (n : I -> X -> X) (raw : forall i z, a (n i z) = m i (a z))
  (el : IsEquiv (m (point I))) (er : IsEquiv (fun i => m i (point Y)))
  (el' : IsEquiv (n (point I))) (er' : IsEquiv (fun i => n i (point X))) :
  {F : PreservesUnits (X;orbit_hspace I X n el' er') (Y;orbit_hspace I Y m el er) a &
   forall x y, chart_product _ _ _ F x y = manuscript_comparison I X Y a m n raw el er el' er' x y}.
Proof.
  revert m n raw el er el' er'.
  revert a. equiv_intro (Build_Equiv _ _ (@pequiv_path X Y) _) p. destruct p.
  intros m n. equiv_intro (equiv_path_forall11 n m)^-1%equiv q. destruct q.
  intros l r l' r'. destruct (path_ishprop l l'), (path_ishprop r r').
  exists (path_preserves_units (idpath ((X;orbit_hspace I X n l r) : HSpaceModel))).
  intros x y. symmetry. apply manuscript_comparison_identity.
Defined.

