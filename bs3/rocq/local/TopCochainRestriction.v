From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require FlagTopCochains BoundaryCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module TopCochainRestriction.
Module C:=BoundaryCochains.BoundaryCochains.
Module G:=FlagTopCochains.FlagTopCochains.
Section Sum.
Context `{Univalence} {I:Type}(A B D:I->Type)(f:forall t,A t->B t)(g:forall t,A t->D t)
 (Z:pType)(k:sig A->loops Z).
Local Definition left:=functor_sigma idmap f.
Local Definition right:=functor_sigma idmap g.
Local Definition enter (t:I):Pushout (f t) (g t)->Pushout left right :=
 Pushout_rec _ (fun b=>pushl (t;b)) (fun d=>pushr (t;d)) (fun a=>pglue (t;a)).
Definition sum_rule (t:I)(x:Pushout (f t) (g t)):
 C.cocycle left right Z k (equiv_sigma_pushout A B D f g (t;x))=
 C.cocycle (f t) (g t) Z (fun a=>k (t;a)) x.
Proof.
 change (C.cocycle left right Z k (enter t x)=C.cocycle (f t) (g t) Z (fun a=>k (t;a)) x).
 revert x. refine (Pushout_ind (fun x=> (C.cocycle left right Z k o enter t) x =
   C.cocycle (f t) (g t) Z (fun a=>k (t;a)) x) (fun _=>1) (fun _=>1) _).
 intro a. rewrite (transport_paths_FlFr (f:=C.cocycle left right Z k o enter t) (g:=C.cocycle (f t) (g t) Z (fun a=>k (t;a))) (pglue a) 1). apply equiv_p1_1q. rewrite ap_compose.
 unfold enter. rewrite (Pushout_rec_beta_pglue (f:=f t) (g:=g t) _ _ _ _ a).
 unfold C.cocycle. rewrite (Pushout_rec_beta_pglue (f:=left) (g:=right) Z (fun _:sig B=>point Z) (fun _:sig D=>point Z) k (t;a)).
 rewrite (Pushout_rec_beta_pglue (f:=f t) (g:=g t) Z (fun _:B t=>point Z) (fun _:D t=>point Z) (fun a=>k (t;a)) a). hott_simpl.
Defined.
End Sum.
Section Marking.
Context `{Univalence} {I J:Type}(F:I->FlagPresentation)(Q:forall t,flag_realization (F t)->Type)
 (A:AbGroup)(c:G.region_charts F Q)(a:G.regions F->A)(m:J->I).
Local Definition F' (j:J):=F(m j).
Local Definition Q' (j:J):=Q(m j).
Definition forget (x:G.total F' Q') : G.total F Q:= (m x.1;x.2).
Definition forget_region (x:G.regions F') : G.regions F:= (m x.1;x.2).
Definition pull_chart (x:G.regions F') := c (forget_region x).
Definition pull_cochain (x:G.regions F') := a (forget_region x).
Local Definition raw_rule (j:J)(e:{u:flag_triangle (F' j)*Circle & Q' j (pushl (FlagCells.boundary_loop (F' j) u))}):
 G.raw F' Q' A pull_chart pull_cochain (j;e)=G.raw F Q A c a (m j;e).
Proof. destruct e as [[i x] v]. reflexivity. Defined.
Definition restriction: G.realize F' Q' A pull_chart pull_cochain=G.realize F Q A c a o forget.
Proof.
 apply path_forall. intros [j v]. unfold G.realize, C.total_chart, forget.
 refine (sum_rule _ _ _ _ _ _ _ j _ @ _ @ (sum_rule _ _ _ _ _ _ _ (m j) _)^).
 apply (ap (fun k=>C.cocycle _ _ K(A,3) k _)),path_forall. intro e. apply raw_rule.
Defined.
End Marking.
End TopCochainRestriction.
