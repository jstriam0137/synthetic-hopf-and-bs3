From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDJoinNaturalityBeta.
Section Encode.
Context {S T:Type}(f g:S->T){x y:S}(p:x=y)(l:f x=g x)(r:f y=g y).
Definition pack:(ap f p @ r = l @ ap g p) <~> (transport (fun z=>f z=g z) p l=r).
Proof.
  refine (equiv_concat_l (transport_paths_FlFr p l) _ oE _).
  refine (equiv_concat_l (concat_pp_p (ap f p)^ l (ap g p)) _ oE _).
  refine (equiv_moveR_Vp _ _ _ oE _). apply equiv_path_inverse.
Defined.
End Encode.
Definition actual {S T:Type}{f g:S->T}(v:f==g){x y:S}(p:x=y):
  pack f g p (v x) (v y) (concat_Ap v p)=apD v p.
Proof. destruct p. cbn. generalize (v x). generalize (g x). intros z []. reflexivity. Defined.
Definition edge {A B T:Type}(f g:Join A B->T)
  (l:forall a,f (joinl a)=g (joinl a))(r:forall b,f (joinr b)=g (joinr b))
  (k:forall a b,ap f (jglue a b) @ r b=l a @ ap g (jglue a b)) (a:A)(b:B):
  concat_Ap (Join_ind_FlFr f g l r k) (jglue a b)=k a b.
Proof.
  apply (equiv_inj (pack f g (jglue a b) (l a) (r b))).
  refine (actual (Join_ind_FlFr f g l r k) _ @ _).
  unfold Join_ind_FlFr. refine (Join_ind_beta_jglue _ l r _ a b @ _).
  unfold pack,moveR_Vp_p_inv. reflexivity.
Defined.
Section Double.
Context {S T U V:Type}(f:S->T)(g:T->V)(i:S->U)(j:U->V)
  {x y:S}(p:x=y)(l:j (i x)=g (f x))(r:j (i y)=g (f y)).
Definition compose_edge (k:ap j (ap i p) @ r=l @ ap g (ap f p)):
  ap (j o i) p @ r=l @ ap (g o f) p :=
  (ap_compose i j p @@ 1) @ k @ (1 @@ (ap_compose f g p)^).
Definition compose_pack (k:ap j (ap i p) @ r=l @ ap g (ap f p)):
  transport_paths_FFlFFr p l @ moveR_Vp_p_inv _ _ _ _ k =
    pack (j o i) (g o f) p l r (compose_edge k).
Proof.
  unfold compose_edge. destruct p. cbn. rewrite (concat_1p k),(concat_p1 k).
  reflexivity.
Defined.
End Double.
Definition composite {A B T U V:Type}(f:Join A B->T)(g:T->V)(i:Join A B->U)(j:U->V)
  (l:forall a,j (i (joinl a))=g (f (joinl a)))
  (r:forall b,j (i (joinr b))=g (f (joinr b)))
  (k:forall a b,ap j (ap i (jglue a b)) @ r b=l a @ ap g (ap f (jglue a b))) (a:A)(b:B):
  concat_Ap (Join_ind_FFlFFr f g i j l r k) (jglue a b)=
  compose_edge f g i j (jglue a b) (l a) (r b) (k a b).
Proof.
  apply (equiv_inj (pack (j o i) (g o f) (jglue a b) (l a) (r b))).
  refine (actual (Join_ind_FFlFFr f g i j l r k) _ @ _).
  unfold Join_ind_FFlFFr. refine (Join_ind_beta_jglue _ l r _ a b @ _).
  exact (compose_pack f g i j _ _ _ _).
Defined.
Section Symmetry.
Context {A B A' B':Type} (f:A->A')(g:B->B')(a:A)(b:B).
Let left:=join_sym A B.
Let right:=join_sym A' B'.
Let forward:=functor_join f g.
Let reverse:=functor_join g f.
Let seam:=jglue a b.
Definition symmetry_cell :
  ap right (ap forward seam) @ 1=1 @ ap reverse (ap left seam) :=
  equiv_p1_1q
    (ap (ap right) (functor_join_beta_jglue f g a b) @
    (join_sym_beta_jglue (f a) (g b) @
    (ap (ap reverse) (join_sym_beta_jglue a b) @
    (ap_V reverse (jglue b a) @ ap inverse (functor_join_beta_jglue g f b a)))^)).
Definition symmetry :
  concat_Ap (join_sym_nat f g) seam=
  compose_edge left reverse forward right seam 1 1 symmetry_cell.
Proof.
  unfold join_sym_nat. lazymatch goal with
  | |- concat_Ap (Join_ind_FFlFFr ?f0 ?g0 ?i0 ?j0 ?l ?r ?k) _ = _ =>
    exact (composite f0 g0 i0 j0 l r k a b)
  end.
Defined.
End Symmetry.
End CDJoinNaturalityBeta.
