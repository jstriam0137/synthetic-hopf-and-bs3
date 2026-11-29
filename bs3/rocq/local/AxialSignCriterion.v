Require BinaryOctahedral.
Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverStabilizer WindingPushout TorsorFundamentalGroup.
Require PositiveQuarterLift TwoElementCharacter.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module AxialSignCriterion.
Module V:=PositiveQuarterLift.PositiveQuarterLift.
Module R:=V.R.
Module C:=TwoElementCharacter.TwoElementCharacter.
Module S:=C.R.
Section Algebra.
Context `{Funext}{A T:Group}(us:GroupIsomorphism A BinaryOctahedral.BinaryOctahedral.q16)(ls:GroupIsomorphism T S.sign_group)
  (h:GroupHomomorphism A T)(onto:forall t,merely(hfiber h t)).
Local Notation g:=(grp_iso_inverse us C.X.a).
Let phi:=grp_homo_compose ls (grp_homo_compose h (grp_iso_inverse us)).
Local Definition full (s:S.sign_group):merely(hfiber phi s).
Proof.
  refine (Trunc_functor (-1) _ (onto (grp_iso_inverse ls s))). intros [x p]. exists (us x).
  exact (ap ls (ap h (eissect us x) @ p) @ eisretr ls s).
Defined.
Definition character (kill:h g=mon_unit):forall x:A,ls(h x)=S.axial_character(us x).
Proof.
  pose (ch:=C.axis_character phi full (ap ls kill @ grp_homo_unit ls)).
  intro x. exact (ap (fun a=>ls(h a)) (eissect us x)^ @ ch(us x)).
Defined.
End Algebra.
Section Lift.
Context `{Univalence}(Y:R.base->Type)(t:Y R.origin).
Let X:=sig Y.
Let w:X:=(R.origin;t).
Let I:=fun x:X=>R.axes x.1.
Let z:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let a:=(w;z):sig I.
Let marks:=fun x:sig I=>R.signs x.1.1 x.2.
Let inc:=inclusion I w z.
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group) (WindingPushout.group_action_on_paths (@pr1 R.base Y) w).
Context (e:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group (Pi1 [X,w]))(over:forall h,q(e h)=R.quotient h).
Context (us:GroupIsomorphism (Pi1 [sig I,a]) BinaryOctahedral.BinaryOctahedral.q16)
  (below:forall g,(us g).1=grp_iso_inverse e (inc g)).
Local Notation x:=(grp_iso_inverse us C.X.a).
Local Definition turn:q(inc x)=V.T.quarter.
Proof.
  refine (ap q ((eisretr e (inc x))^ @ ap e (below x)^) @ over (us x).1 @ _).
  exact (ap R.quotient (ap pr1 (eisretr us C.X.a))).
Defined.
Context {T:Group}(h:GroupHomomorphism (Pi1[sig I,a]) T)(onto:forall s,merely(hfiber h s))
  (kills:forall (sv:marks a)(p:Pi1 [sig marks,(a;sv)]),h(inclusion marks a sv p)=mon_unit).
Definition axial (ls:GroupIsomorphism T S.sign_group):forall g,ls(h g)=S.axial_character(us g).
Proof.
  apply (character us ls h onto).
  pose (u:=V.quarter_lifts Y t x turn). exact (ap h u.2^ @ kills _ u.1).
Defined.
End Lift.
End AxialSignCriterion.
