From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import ClassifyingSpace WhiteheadsPrinciple.
From HoTT.WildCat Require Import Core.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module RealizeLoopTransfer.
Section Realization.
Context `{Univalence} (X Y:pType) (cx:IsConnected (Tr 0) X) (tx:IsTrunc 1 X) (ty:IsTrunc 1 Y).
Local Definition G := @LoopGroup X tx.
Local Definition counit : pClassifyingSpace G ->* X :=
  @pClassifyingSpace_rec G X tx idmap (fun _ _=>1).
Local Definition counit_equiv : IsEquiv counit.
Proof.
  apply isequiv_is0connected_isequiv_loops. snapply (cancelR_isequiv bloop). 1:exact _.
  apply (isequiv_homotopic' (equiv_idmap (loops X))). intro p.
  exact (@pClassifyingSpace_rec_beta_bloop G X tx idmap (fun _ _=>1) p)^.
Defined.
Local Definition chart := Build_Equiv _ _ counit counit_equiv.
Context (u:loops X->loops Y)(mult:forall p q,u(p@q)=u p @ u q).
Local Definition rec := @ClassifyingSpace_rec G Y ty (point Y) u mult.
Definition realized:X->Y := rec o chart^-1.
Local Definition beta:realized o chart==rec := fun a=>ap rec (eissect chart a).
Definition at_point:realized (point X)=point Y := beta bbase.
Local Definition conjugate_naturality {A C:Type}{l r:A->C}(h:l==r){a:A}(p:a=a):
  (h a)^ @ ap l p @ h a=ap r p.
Proof.
  refine (concat_pp_p _ _ _ @ whiskerL _ (concat_Ap h p) @ _).
  hott_simpl.
Defined.
Definition on_loops (p:loops X):at_point^ @ ap realized p @ at_point=u p.
Proof.
  pose (k:=@ClassifyingSpace_rec_beta_bloop G X tx (point X) idmap (fun _ _=>1) p).
  refine (ap (fun q=>at_point^ @ ap realized q @ at_point) k^ @ _).
  rewrite <- (ap_compose chart realized (@bloop G p)).
  exact (conjugate_naturality beta (@bloop G p) @ @ClassifyingSpace_rec_beta_bloop G Y ty (point Y) u mult p).
Defined.
End Realization.
Definition retract `{Univalence} {A B:Type}(i:A->B)(a:A)
  (ca:IsConnected (Tr 0) A)(cb:IsConnected (Tr 0) B)(ta:IsTrunc 1 A)(tb:IsTrunc 1 B)
  (u:(i a=i a)->(a=a))(mult:forall p q,u(p@q)=u p @ u q)
  (restricts:IsEquiv (u o @ap A B i a a)): {r:B->A & r o i == idmap}.
Proof.
  pose (t:=realized [B,i a] [A,a] cb tb ta u mult).
  pose (at_a:=at_point [B,i a] [A,a] cb tb ta u mult).
  pose (k:=Build_pMap (t o i) at_a : [A,a]->*[A,a]).
  assert (ek:IsEquiv k).
  { apply isequiv_is0connected_isequiv_loops.
    apply (isequiv_homotopic' (Build_Equiv _ _ (u o @ap A B i a a) restricts)).
    intro q. symmetry. refine (concat_p_pp at_a^ _ at_a @ ap (fun l=>at_a^ @ l @ at_a) (ap_compose i t q) @ _).
    exact (on_loops [B,i a] [A,a] cb tb ta u mult (ap i q)). }
  exists ((Build_Equiv _ _ k ek)^-1 o t). intro x. exact (eissect k x).
Defined.
End RealizeLoopTransfer.
