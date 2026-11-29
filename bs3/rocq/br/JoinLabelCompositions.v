(** A checkerboard join diagram with six independently varying vertex
    types. Changing the two output types by equivalences has a universal
    computation on every left or right source row. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.Core.
From Octonionic Require Import JoinRec2Naturality BRDiamondNaturality BRDiamondComposition.
Local Open Scope path_scope.

Record join_labels (A B C D L R:Type) := {
  label_ac : A->C->L; label_bd : B->D->L;
  label_bc : B->C->R; label_ad : A->D->R;
  label_square : forall a b c d, Diamond (label_ac a c) (label_bd b d)
                                           (label_bc b c) (label_ad a d)
}.
Arguments Build_join_labels {A B C D L R} _ _ _ _ _.
Arguments label_ac {A B C D L R} _ _ _.
Arguments label_bd {A B C D L R} _ _ _.
Arguments label_bc {A B C D L R} _ _ _.
Arguments label_ad {A B C D L R} _ _ _.
Arguments label_square {A B C D L R} _ _ _ _ _.

Definition label_data {A B C D L R} (q:join_labels A B C D L R) :=
  Build_Join2Data (fun a c=>@joinl L R (label_ac q a c)) (fun a d=>joinr (label_ad q a d))
   (fun b c=>joinr (label_bc q b c)) (fun b d=>joinl (label_bd q b d))
   (fun a c d=>jglue _ _) (fun b c d=>(jglue _ _)^)
   (fun c a b=>jglue _ _) (fun d a b=>(jglue _ _)^)
   (fun a b c d=>(sq_path^-1 (label_square q a b c d))^).

Definition move_labels {A B C D L R L' R'} (f:L->L') (g:R->R') (q:join_labels A B C D L R) :=
  Build_join_labels (fun a c=>f (label_ac q a c)) (fun b d=>f (label_bd q b d))
    (fun b c=>g (label_bc q b c)) (fun a d=>g (label_ad q a d))
    (fun a b c d=>diamond_map f g (label_square q a b c d)).

Local Definition label_square_id `{Funext} {A B C D L R} (q:join_labels A B C D L R) :
  (fun a b c d=>diamond_map idmap idmap (label_square q a b c d)) = label_square q.
Proof. funext a b c d. exact (diamond_map_identity (label_square q a b c d)). Defined.

Definition label_move_id `{Funext} {A B C D L R} (q:join_labels A B C D L R)
  : move_labels idmap idmap q=q.
Proof.
  destruct q as [ac bd bc ad cells].
  exact (ap (Build_join_labels ac bd bc ad) (label_square_id (Build_join_labels ac bd bc ad cells))).
Defined.

Definition unary_pre `{Univalence} {L R C D U V} (h:C->L) (k:D->R)
  (f:U<~>C) (g:V<~>D) (y:Join U V) :
  functor_join h k (functor_join f g y)=functor_join (h o f) (k o g) y.
Proof.
  revert U f V g y. srapply equiv_induction_inv. srapply equiv_induction_inv.
  intro y. exact (ap (functor_join h k) (functor_join_idmap y)).
Defined.

Definition label_pre_on_left `{Univalence} {A B C D L R U V} (q:join_labels A B C D L R)
  (f:U<~>C) (g:V<~>D) (a:A) (y:Join U V) :
  evaluate_join2_precompose_r (label_data q) f g (joinl a) y =
     unary_pre (label_ac q a) (label_ad q a) f g y.
Proof.
  revert U f V g y. srapply equiv_induction_inv. srapply equiv_induction_inv.
  intro y. unfold evaluate_join2_precompose_r,unary_pre.
  rewrite !equiv_induction_inv_comp. reflexivity.
Defined.

Definition label_evaluate_post `{Univalence} {A B C D L R L' R'}
  (f:L<~>L') (g:R<~>R') (q:join_labels A B C D L R) (x:Join A B) (y:Join C D) :
  functor_join f g (evaluate_join2 (label_data q) x y)
    =evaluate_join2 (label_data (move_labels f g q)) x y.
Proof.
  revert L' f R' g. srapply equiv_induction. srapply equiv_induction.
  exact (functor_join_idmap _ @ ap (fun t=>evaluate_join2 (label_data t) x y) (label_move_id q)^).
Defined.

Definition unary_post `{Univalence} {C D L R L' R'} (h:L<~>L') (k:R<~>R')
  (f:C->L) (g:D->R) (y:Join C D) :
  functor_join h k (functor_join f g y)=functor_join (h o f) (k o g) y.
Proof.
  revert L' h R' k. srapply equiv_induction. srapply equiv_induction.
  exact (functor_join_idmap _).
Defined.

Local Definition apply_const_path {A B} {x y:A} (p:x=y) (k:B) : ap (fun _ : A=>k) p=1.
Proof. destruct p. reflexivity. Defined.

Local Definition label_left_fixed {A B C D L R} (q:join_labels A B C D L R)
  {s t:forall a b c d,Diamond (label_ac q a c) (label_bd q b d) (label_bc q b c) (label_ad q a d)}
  (p:s=t) (a:A) (y:Join C D):
  ap (fun d=>evaluate_join2 (label_data d) (joinl a) y)
    (ap (Build_join_labels (label_ac q) (label_bd q) (label_bc q) (label_ad q)) p)^=1.
Proof. destruct p. reflexivity. Defined.

Definition label_evaluate_on_left `{Univalence} {A B C D L R L' R'} (f:L<~>L') (g:R<~>R')
  (q:join_labels A B C D L R) (a:A) (y:Join C D) :
  label_evaluate_post f g q (joinl a) y=unary_post f g (label_ac q a) (label_ad q a) y.
Proof.
  revert L' f R' g. srapply equiv_induction. srapply equiv_induction.
  unfold label_evaluate_post,unary_post. rewrite !equiv_induction_comp.
  refine (ap (fun p=>_ @ p) _ @ concat_p1 _).
  destruct q as [ac bd bc ad cells]. unfold label_move_id.
  exact (label_left_fixed (Build_join_labels ac bd bc ad cells)
    (label_square_id (Build_join_labels ac bd bc ad cells)) a y).
Defined.

Definition unary_compositions_agree `{Univalence} {U V C D L R} (h:C<~>L) (k:D<~>R)
  (f:U<~>C) (g:V<~>D) (y:Join U V) :
  unary_pre h k f g y=unary_post h k f g y.
Proof.
  revert L h R k U f V g y.
  srapply equiv_induction. srapply equiv_induction.
  srapply equiv_induction_inv. srapply equiv_induction_inv.
  intro y. unfold unary_pre,unary_post.
  rewrite !equiv_induction_inv_comp, !equiv_induction_comp.
  apply (cancelR _ _ (functor_join_idmap y)).
  exact (concat_A1p functor_join_idmap (functor_join_idmap y)).
Defined.
