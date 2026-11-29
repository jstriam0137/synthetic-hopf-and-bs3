Require OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverStabilizer MarkedMonodromy NestedMark WindingPushout TorsorFundamentalGroup.
Require Import MarkedMonodromyWithSet.
Require TriangleRotationLifts.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module PositiveQuarterLift.
Module T:=TriangleRotationLifts.TriangleRotationLifts.
Module R:=T.R.
Local Notation pole:=(OctahedralAction.OctahedralAction.z_axis,true).
Section NestedCover.
Context `{Univalence}{X:Type}(V I:X->Type)(vs:forall x,IsHSet(V x))(isets:forall x,IsHSet(I x))
  (f:forall x,V x->I x)(x:X)(i:I x)(v:V x)(h:f x v=i).
Let A:=sig I.
Let a:=(x;i):A.
Let F:=fun u:A=>hfiber (f u.1) u.2.
Let b:=(v;h):F a.
Definition nested_lift (g:Pi1 [A,a])(p:monodromy V vs x v (inclusion I x i g)=v):
  hfiber (inclusion F a b) g.
Proof.
  exact (@cover_pi_lift _ A F _ a b g (nested_mark_fixed V I vs isets f x i v h g p)).
Defined.
End NestedCover.
Section Cover.
Context `{Univalence}(Y:R.base->Type)(t:Y R.origin).
Let X:=sig Y.
Let w:X:=(R.origin;t).
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group) (WindingPushout.group_action_on_paths (@pr1 R.base Y) w).
Let I:=fun x:X=>R.axes x.1.
Let V:=fun x:X=>R.vertices x.1.
Let vs:=fun x:X=>(_ : IsHSet(V x)).
Let isets:=fun x:X=>(_ : IsHSet(I x)).
Let forget:=fun x:X=>R.forget_sign x.1.
Let ax:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let v:=R.vertices_at_origin^-1 pole.
Local Definition underlying:forget w v=ax.
Proof.
 apply (equiv_inj R.axes_at_origin).
 exact (ap fst (eisretr R.vertices_at_origin pole) @ (eisretr R.axes_at_origin OctahedralAction.OctahedralAction.z_axis)^).
Defined.
Let a:=(w;ax):sig I.
Let sv:=(v;underlying):hfiber (forget w) ax.
Let signs:=fun u:sig I=>hfiber (forget u.1) u.2.
Let inc:=inclusion I w ax.
Local Definition positive (g:Pi1 [sig I,a])(fixed:q (inc g)=T.quarter):
  monodromy V vs w v (inc g)=v.
Proof.
 refine ((@mark_at _ R.rotation_group OctahedralAction.OctahedralAction.vertex _ R.act Y t vs v pole
  (eisretr R.vertices_at_origin _) (equiv_isequiv R.vertices_at_origin) (inc g))^-1 _).
 exact (ap (fun r=>R.act (R.inverse r) pole) fixed).
Defined.
Definition quarter_lifts (g:Pi1 [sig I,a])(turn:q (inc g)=T.quarter):
 hfiber (inclusion signs a sv) g.
Proof.
 exact (nested_lift V I vs isets forget w ax v underlying g (positive g turn)).
Defined.
End Cover.
End PositiveQuarterLift.
