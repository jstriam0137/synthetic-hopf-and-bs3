From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverStabilizer.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Section Coordinates.
Context `{Univalence} {X:Type}(F:X->Type)(finite_set:forall x,IsHSet (F x))(x:X)(v:F x).
Let m:=(x;v):sig F.
Let K:=Pi1 [X,x].
Let L:=Pi1 [sig F,m].
Let inc:=inclusion F x v.
Let fixed:=fun g:K=>monodromy F finite_set x v g=v.
Context {Q:Group}(e:GroupIsomorphism Q K)(S:Subgroup Q)
 (to_mem:forall h,fixed(e h)->S h)
 (to_fix:forall h,S h->fixed(e h)).
Let read:=grp_homo_compose (grp_iso_inverse e) inc.
Local Definition member (u:L):S (read u).
Proof.
 apply to_mem. unfold fixed. exact (ap (monodromy F finite_set x v) (eisretr e (inc u)) @
  cover_pi_fixes F finite_set x v u).
Defined.
Local Definition hom:GroupHomomorphism L S.
Proof.
 refine (@Build_GroupHomomorphism L S (fun g=>(read g;member g)) _).
 intros a b. apply path_sigma_hprop. exact (grp_homo_op read a b).
Defined.
Local Definition preimage (s:S):hfiber hom s.
Proof.
 destruct s as [h p]. destruct (cover_pi_lift F finite_set x v (e h) (to_fix h p)) as [l u].
 exists l. apply path_sigma_hprop. exact (ap (grp_iso_inverse e) u @ eissect e h).
Defined.
Definition cover_subgroup_iso:GroupIsomorphism L S.
Proof.
 refine (Build_GroupIsomorphism _ _ hom _). apply isequiv_contr_map. intro s.
 refine (@contr_inhabited_hprop _ _ (preimage s)). apply hprop_allpath.
 intros [l h] [l' h']. apply path_sigma_hprop.
 apply (cover_pi_injective F finite_set x v). apply (equiv_inj (equiv_groupisomorphism (grp_iso_inverse e))).
 exact (ap pr1 (h @ h'^)).
Defined.
Definition cover_subgroup_projects (l:L):(cover_subgroup_iso l).1=(grp_iso_inverse e)(inc l):=idpath.
End Coordinates.
