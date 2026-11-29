(** Changes of coordinates in the two arguments of the library join recursor.
    The reindexed data retain exactly the original interchange witness. *)
From HoTT Require Import Basics Types Homotopy.Join.Core.
Local Open Scope path_scope.

Record Join2Data (A B C D P:Type) := {
  jl_l : A -> C -> P;
  jl_r : A -> D -> P;
  jr_l : B -> C -> P;
  jr_r : B -> D -> P;
  jl_edge : forall a c d, jl_l a c = jl_r a d;
  jr_edge : forall b c d, jr_l b c = jr_r b d;
  jedge_l : forall c a b, jl_l a c = jr_l b c;
  jedge_r : forall d a b, jl_r a d = jr_r b d;
  j_interchange : forall a b c d,
    jl_edge a c d @ jedge_r d a b = jedge_l c a b @ jr_edge b c d
}.
Arguments Build_Join2Data {A B C D P} _ _ _ _ _ _ _ _ _.
Arguments jl_l {A B C D P} _ _ _.
Arguments jl_r {A B C D P} _ _ _.
Arguments jr_l {A B C D P} _ _ _.
Arguments jr_r {A B C D P} _ _ _.
Arguments jl_edge {A B C D P} _ _ _ _.
Arguments jr_edge {A B C D P} _ _ _ _.
Arguments jedge_l {A B C D P} _ _ _ _.
Arguments jedge_r {A B C D P} _ _ _ _.
Arguments j_interchange {A B C D P} _ _ _ _ _.

Definition evaluate_join2 {A B C D P} (r:Join2Data A B C D P)
  := Join_rec2 P (jl_l r) (jl_r r) (jr_l r) (jr_r r)
       (jl_edge r) (jr_edge r) (jedge_l r) (jedge_r r) (j_interchange r).

Definition reindex_join2_l {A B C D P U V} (r:Join2Data A B C D P)
  (f:U->A) (g:V->B) : Join2Data U V C D P :=
  Build_Join2Data (fun u=>jl_l r (f u)) (fun u=>jl_r r (f u))
    (fun v=>jr_l r (g v)) (fun v=>jr_r r (g v))
    (fun u=>jl_edge r (f u)) (fun v=>jr_edge r (g v))
    (fun c u v=>jedge_l r c (f u) (g v)) (fun d u v=>jedge_r r d (f u) (g v))
    (fun u v=>j_interchange r (f u) (g v)).

Definition reindex_join2_r {A B C D P U V} (r:Join2Data A B C D P)
  (f:U->C) (g:V->D) : Join2Data A B U V P :=
  Build_Join2Data (fun a u=>jl_l r a (f u)) (fun a v=>jl_r r a (g v))
    (fun b u=>jr_l r b (f u)) (fun b v=>jr_r r b (g v))
    (fun a u v=>jl_edge r a (f u) (g v)) (fun b u v=>jr_edge r b (f u) (g v))
    (fun u=>jedge_l r (f u)) (fun v=>jedge_r r (g v))
    (fun a b u v=>j_interchange r a b (f u) (g v)).

Definition evaluate_join2_precompose_l `{Univalence} {A B C D P}
  (r:Join2Data A B C D P) {U V} (f:U<~>A) (g:V<~>B) (x:Join U V) (y:Join C D)
  : evaluate_join2 r (functor_join f g x) y = evaluate_join2 (reindex_join2_l r f g) x y.
Proof.
  revert U f V g x y. srapply equiv_induction_inv. srapply equiv_induction_inv.
  intros x y. exact (ap (fun t=>evaluate_join2 r t y) (functor_join_idmap x)).
Defined.

Definition join2_path_action {P Q} (f:P->Q)
  := forall (x y:P), x=y -> f x=f y.

Definition join2_square_action {P Q} {f:P->Q} (k:join2_path_action f)
  := forall (x y u v:P) (p:x=y) (q:u=v) (r:x=u) (s:y=v),
      p @ s = r @ q -> k _ _ p @ k _ _ s = k _ _ r @ k _ _ q.

Definition join2_action {P Q} (f:P->Q) := { k:join2_path_action f & join2_square_action k }.

Definition ap_join2_action {P Q} (f:P->Q) : join2_action f :=
  (fun _ _ p=>ap f p; fun _ _ _ _ p q r s cell=>
    (ap_pp f p s)^ @ ap (ap f) cell @ ap_pp f r q).

Definition id_join2_action (P:Type) : join2_action (idmap:P->P) :=
  (fun _ _ p=>p; fun _ _ _ _ p q r s cell=>cell).

Definition post_join2_action {A B C D P Q} (r:Join2Data A B C D P)
  (f:P->Q) (k:join2_action f) : Join2Data A B C D Q :=
  Build_Join2Data (fun a c=>f (jl_l r a c)) (fun a d=>f (jl_r r a d))
    (fun b c=>f (jr_l r b c)) (fun b d=>f (jr_r r b d))
    (fun a c d=>k.1 _ _ (jl_edge r a c d)) (fun b c d=>k.1 _ _ (jr_edge r b c d))
    (fun c a b=>k.1 _ _ (jedge_l r c a b)) (fun d a b=>k.1 _ _ (jedge_r r d a b))
    (fun a b c d=>k.2 _ _ _ _ _ _ _ _ (j_interchange r a b c d)).

Definition postcompose_join2 {A B C D P Q} (r:Join2Data A B C D P)
  (f:P->Q) := post_join2_action r f (ap_join2_action f).

(** The total type of a square with all four edges variable retracts to
    one vertex. This form uses the same polygon equality as Join_rec2. *)
Definition polygon_ind {P} (F:forall (x y u v:P) (p:x=y) (q:u=v)
    (r:x=u) (s:y=v), p @ s = r @ q -> Type)
    (base:forall x, F x x x x 1 1 1 1 1)
    (x y u v:P) (p:x=y) (q:u=v) (r:x=u) (s:y=v) (cell:p@s=r@q)
  : F x y u v p q r s cell.
Proof.
  destruct p,r,q.
  exact (transport (fun t:{t:x=x & 1 @ t=1 @ 1} => F x x x x 1 1 1 t.1 t.2)
    (@path_contr _ (contr_map_isequiv (equiv_concat_l 1 x) (1@1)) (1;1) (s;cell)) (base x)).
Defined.

Definition normalized_join2_actions_equal `{Funext} {P Q} {f:P->Q}
  (k l:join2_action f) (h:k.1=l.1)
  (a:forall x, k.2 x x x x 1 1 1 1 1 = 1)
  (b:forall x, l.2 x x x x 1 1 1 1 1 = 1)
  : k=l.
Proof.
  destruct k as [k s], l as [l t]; cbn in h,a,b. destruct h.
  apply (path_sigma' _ 1). funext x y u. funext v p q. funext r z cell.
  revert x y u v p q r z cell. srapply polygon_ind.
  intro x. exact (a x @ (b x)^).
Defined.

Definition ap_identity_join2 `{Funext} (P:Type)
  : ap_join2_action (idmap:P->P) = id_join2_action P.
Proof.
  apply normalized_join2_actions_equal.
  - funext x y p. destruct p. reflexivity.
  - reflexivity.
  - reflexivity.
Defined.

Definition evaluate_join2_postcompose `{Univalence} {A B C D P Q}
  (r:Join2Data A B C D P) (e:P<~>Q) (x:Join A B) (y:Join C D)
  : e (evaluate_join2 r x y) = evaluate_join2 (postcompose_join2 r e) x y.
Proof.
  refine (equiv_induction (fun T (h:P<~>T) =>
    h (evaluate_join2 r x y) = evaluate_join2 (postcompose_join2 r h) x y) _ Q e).
  exact ((ap (fun k=>evaluate_join2 (post_join2_action r idmap k) x y)
      (ap_identity_join2 P))^).
Defined.

Definition evaluate_join2_precompose_r `{Univalence} {A B C D P}
  (r:Join2Data A B C D P) {U V} (f:U<~>C) (g:V<~>D) (x:Join A B) (y:Join U V)
  : evaluate_join2 r x (functor_join f g y) = evaluate_join2 (reindex_join2_r r f g) x y.
Proof.
  revert U f V g x y. srapply equiv_induction_inv. srapply equiv_induction_inv.
  intros x y. exact (ap (evaluate_join2 r x) (functor_join_idmap y)).
Defined.
