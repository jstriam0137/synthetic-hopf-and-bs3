From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require Import ClassExtensionData.
Require ClassExtension.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Require Import RelativeClassSection.
Module RelativeDetection.
Import RelativeClassSection.RelativeClassSection.
Section Detection.
Local Opaque B.bundle induced nullity.
Context `{Univalence}{G Hh:Group}(j:GroupHomomorphism G Hh)(g:G)(r:Hh)
  (g4:(g*g)*(g*g)=mon_unit)
  (detect:forall (b:extension_data Hh)(x y:total b),proj b x=r->proj b y=j g->
    (y*y)*(y*y)=mon_unit->{s:GroupHomomorphism Hh (total b) & forall h,proj b(s h)=h}).
Context (Z:Type)(hz:IsTrunc 2 Z)(sc:IsConnected (Tr 1) Z)(f:ClassifyingSpace Hh->Z)(n:nullity j f).
Let b:=B.bundle Hh Z hz f.
Let s:GroupHomomorphism G (total b):=lift j hz f n.
Let y:total b:=s g.
Local Definition py:proj b y=j g:=projects j hz f n g.
Local Definition onto:merely(hfiber (proj b) r):=surjects Hh Z hz f sc r.
Local Definition y4:(y*y)*(y*y)=mon_unit.
Proof.
  pose (k:=(grp_homo_op s g g)^).
  exact (ap011 (.*.) k k @ (grp_homo_op s _ _)^ @ ap s g4 @ grp_homo_unit s).
Defined.
Local Opaque B.bundle.
Definition detects:merely(zero f).
Proof.
  refine (Trunc_functor (-1) _ onto). intros [x p].
  exact (B.section_to_null Hh Z hz f (detect b x y p py y4)).
Defined.
End Detection.
End RelativeDetection.
