From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces Require Import Circle Spheres BAut.Bool.
Require Import UniversalAxis ProjectivePlane PolygonPolarChart EquatorPermutations.
Require FlagFrameIsotopy.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module MarkedPolygonReversal.
Section Anchor.
Context `{Univalence} {X:pType} (conn:IsConnected (Tr 0) X) {Y V:Type} {b c:V}
  (e:Y<~>(b=c)) (hy:IsTrunc 1 Y) (f g:X->Y) (u:f (point X)=g (point X)).
Local Definition family := @Build_pFam X (fun x=>f x=g x) u.
Definition based_comparison (h:merely (f==g)) : pForall X family.
Proof.
  assert (only : IsHProp (pForall X family)).
  { exact (@istrunc_pforall _ (-1) (-1) X conn family (fun x=>@istrunc_paths _ 0 hy _ _)). }
  strip_truncations.
  pose (w:=u @ (h (point X))^).
  pose (spread:=fun z:Y => (equiv_ap e z z)^-1
    (FlagFrameIsotopy.spread_loop (e (f (point X))) (ap e w) (e z))).
  refine (@Build_pForall X family (fun x=>spread (f x) @ h x) _).
  unfold spread. rewrite FlagFrameIsotopy.spread_loop_at.
  refine (whiskerR (eissect (equiv_ap e (f (point X)) (f (point X))) w) (h (point X)) @ _).
  unfold w. apply concat_pV_p.
Defined.
End Anchor.
Section Polygon.
Context `{Univalence} (Z:BAut Bool) {C:Set} (j:Join Bool Z <~> C)
  (swap:Z<~>Z) (apart:forall s,swap s<>s) (a:C->C) (arc:forall s:Z,forall y,y=a y).
Local Notation J := (Join Bool Z).
Local Notation north := (@joinl Bool Z true).
Local Notation south := (@joinl Bool Z false).
Context (endpoint:a (j north)=j south).
Local Notation r := (functor_join negb swap).
Local Notation T := (polar_labels Z).
Local Definition based_reversal : pForall [J,north]
  (@Build_pFam [J,north] (fun x:J => a(j x)=j(r x)) endpoint).
Proof.
  pose (e:=pointed_equiv_equiv (polar_radius T) oE equiv_join_susp Z oE j^-1).
  simple refine (based_comparison (X:=[J,north]) _ e _ (a o j) (j o r) endpoint _).
  - pose proof (PlaneMonodromy.is_circle_at T) as q. strip_truncations.
    napply (isconnected_equiv' 0 (Susp Z) (equiv_join_susp Z)^-1).
    change (IsConnected (Tr 0) (PlaneMonodromy.circle_at T)). rewrite q. exact _.
  - napply (istrunc_equiv_istrunc _ e^-1).
    exact (@istrunc_paths _ 1 (istrunc_truncation 2 _) _ _).
  - pose proof (FlagFrameIsotopy.square_antipode_free Z) as free.
    pose proof (merely_inhab_baut_bool Z) as t. strip_truncations. apply tr. intro x.
    refine ((arc t (j x))^ @ ap j _).
    refine ((free x)^ @ _). apply functor2_join; [reflexivity|].
    exact (fixed_point_free_swap Z swap apart).
Defined.
Definition commutes : a o j == j o r := based_reversal.
Definition commutes_north : commutes north=endpoint := dpoint_eq based_reversal.
End Polygon.
End MarkedPolygonReversal.
