From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Spaces Require Import Finite.Fin.
Local Open Scope path_scope.

(** Transfer along a three-sheeted covering.  The formula is independent
    of the ordering of the sheets, and concatenating lifted paths computes
    its multiplication law. *)
Module TripleSheetTransfer.
Inductive Three := one | two | three.
Definition positions : Three <~> Fin 3.
Proof.
  snapply equiv_adjointify.
  - intros []; [exact (inl (inl (inr tt))) | exact (inl (inr tt)) | exact (inr tt)].
  - intros [[[[]|[]]|[]]|[]]; [exact one|exact two|exact three].
  - intros [[[[]|[]]|[]]|[]]; reflexivity.
  - intros []; reflexivity.
Defined.

Section Norm.
Context {X:Type} (x:X) (comm:forall p q:x=x, p@q=q@p).
Local Definition prod (f:Three->x=x) := f one @ (f two @ f three).
Local Definition swap_last (p q r:x=x) : p @ (q @ r)=p @ (r @ q) := whiskerL p (comm q r).
Local Definition swap_first (p q r:x=x) : p @ (q @ r)=q @ (p @ r) :=
  concat_p_pp p q r @ whiskerR (comm p q) r @ concat_pp_p q p r.
Local Definition norm_perm (perm:Three<~>Three)(f:Three->x=x) : prod (f o perm)=prod f.
Proof.
  assert (distinct:forall i j:Three, perm i=perm j->i=j) by exact (fun i j=>equiv_inj perm).
  assert (ordered:forall a b c,perm one=a -> perm two=b -> perm three=c ->
    f a @ (f b @ f c)=f one @ (f two @ f three)).
  { intros [] [] [] p q r;
    try (exfalso; first [pose proof (distinct one two (p@q^)) as bad |
      pose proof (distinct one three (p@r^)) as bad |
      pose proof (distinct two three (q@r^)) as bad]; discriminate bad).
  all: first [reflexivity | apply swap_first | apply swap_last |
    exact (swap_first _ _ _ @ swap_last _ _ _) |
    exact (swap_last _ _ _ @ swap_first _ _ _) |
    exact (swap_first _ _ _ @ swap_last _ _ _ @ swap_first _ _ _)]. }
  exact (ordered _ _ _ 1 1 1).
Defined.
Local Definition norm_product (f g:Three->x=x) :
  prod (fun i=>f i @ g i)=prod f @ prod g.
Proof.
  unfold prod. repeat rewrite concat_pp_p.
  rewrite (swap_first (g two) (f three) (g three)).
  rewrite (swap_first (g one) (f two) _), (swap_first (g one) (f three) _). reflexivity.
Defined.
End Norm.

Section Cover.
Context `{Funext} {B:Type} (F:B->Type) (j:sig F).
Definition edge {b c:B} (u:forall i:F b,j=(b;i)) (v:forall i:F c,j=(c;i))
  (p:b=c) (i:F b): j=j := u i @ path_sigma' F p 1 @ (v (transport F p i))^.
Definition edge_concat {b c d:B} (u:forall i:F b,j=(b;i)) (v:forall i:F c,j=(c;i))
  (w:forall i:F d,j=(d;i)) (p:b=c)(q:c=d)(i:F b):
  edge u w (p@q) i=edge u v p i @ edge v w q (transport F p i).
Proof. destruct p,q. unfold edge. cbn. hott_simpl. Defined.
Definition project_edge {b c:B} (u:forall i:F b,j=(b;i)) (v:forall i:F c,j=(c;i))
  (p:b=c)(i:F b):ap pr1 (edge u v p i)=ap pr1 (u i) @ p @ (ap pr1 (v (transport F p i)))^.
Proof. destruct p. unfold edge. rewrite !ap_pp, ap_V. reflexivity. Defined.
Context (comm:forall p q:j=j,p@q=q@p) (b:B) (labels:Three<~>F b)
  (routes:forall i:F b,j=(b;i)).
Definition transfer (p:b=b) := prod j (fun i=>edge routes routes p (labels i)).
Definition transfer_concat (p q:b=b):transfer (p@q)=transfer p @ transfer q.
Proof.
  pose (perm:=labels^-1 oE equiv_transport F p oE labels).
  unfold transfer.
  refine (ap (prod j) (path_forall _ _ (fun i=>edge_concat routes routes routes p q (labels i))) @ _).
  refine (norm_product j comm _ _ @ whiskerL _ _).
  refine (_ @ norm_perm j comm perm (fun i=>edge routes routes q (labels i))).
  apply ap, path_forall. intro i. exact (ap (edge routes routes q) (eisretr labels _)^).
Defined.
End Cover.
End TripleSheetTransfer.
