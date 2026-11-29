From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
Require AngularRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module AngularSector.
Record sector {N D Y:Type}(l r:D->N)(read:Coeq l r->Y)(north:Y) := {
  member:N->Type;
  member_prop:forall x,IsHProp (member x);
  radius:forall x,member x->north=read (coeq x);
  commute:forall d (a:member (l d))(b:member (r d)),
    radius _ a @ ap read (cglue d)=radius _ b
}.
Arguments member {N D Y l r read north} _ _.
Arguments member_prop {N D Y l r read north} _ _.
Arguments radius {N D Y l r read north} _ _ _.
Arguments commute {N D Y l r read north} _ _ _ _.

Section Coordinates.
Context {N E K D Y:Type}(l r:E->N)(s t:D->K)(dart:E<~>D)(vertex:N<~>K)
 (p:forall e,vertex(l e)=s(dart e))(q:forall e,vertex(r e)=t(dart e)).
Local Notation f := (functor_coeq dart vertex p q).
Context (read:Coeq l r->Y)(new:Coeq s t->Y)(same:new o f==read)(north:Y).
Definition push (c:sector l r read north):sector s t new north.
Proof.
 simple refine (Build_sector _ _ _ _ _ _ _ _ _ _ _).
 - exact (AngularRelabel.AngularRelabel.mark vertex (member c)).
 - exact (AngularRelabel.AngularRelabel.unique vertex (member c) (member_prop c)).
 - exact (AngularRelabel.AngularRelabel.origin l r s t dart vertex p q read new same north
     (member c) (radius c)).
 - exact (AngularRelabel.AngularRelabel.raw_dart l r s t dart vertex p q read new same north
     (member c) (member_prop c) (radius c) (commute c)).
Defined.
Context (c:sector s t new north).
Local Definition slide {x y:K}(h:x=y)(a:member c x)(b:member c y) :
 radius c _ a @ ap (new o coeq) h=radius c _ b.
Proof. destruct h. exact (concat_p1 _ @ ap (radius c _) (@path_ishprop _ (member_prop c _) a b)). Defined.
Local Definition reindexed (e:E)(a:member c (vertex(l e)))(b:member c (vertex(r e))):
 radius c _ a @ ap (new o f) (cglue e)=radius c _ b.
Proof.
 pose (pl:=p e). pose (pr:=q e).
 pose (a':=transport (member c) pl a). pose (b':=transport (member c) pr b).
 refine (whiskerL _ (AngularRelabel.AngularRelabel.read_dart l r s t dart vertex p q new e) @ _).
 refine ((concat_p_pp _ _ _) @ whiskerR (concat_p_pp _ _ _) _ @ _).
 refine (whiskerR (whiskerR (slide pl a a') _) _ @ _).
 refine (whiskerR (commute c (dart e) a' b') _ @ _).
 exact (whiskerR (slide pr b b')^ _ @ concat_pp_V _ _).
Defined.
Definition pull : sector l r read north.
Proof.
 simple refine (Build_sector _ _ _ _ _ _ _ (member c o vertex) (fun x=>member_prop c _) _ _).
 - intros x a. exact (radius c _ a @ same (coeq x)).
 - intros e a b.
   refine (concat_pp_p _ _ _ @ whiskerL _ (concat_Ap same (cglue e))^ @ _).
   exact (concat_p_pp _ _ _ @ whiskerR (reindexed e a b) _).
Defined.
End Coordinates.
End AngularSector.
