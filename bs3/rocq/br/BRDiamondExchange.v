(** Exchanging the complex summands and negating both phases exchanges
    the two contractions of the normalized BR square. *)
From HoTT Require Import Basics Types Cubical.DPath Cubical.PathSquare Homotopy.Suspension
  Homotopy.Join.Core Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import BRDiamond BRDiamondNaturality BRDiamondSymmetry.
Local Open Scope path_scope.

Local Definition conjugate_inverse_edge {X Y} (f:X->Y) {x y:X} {p:x=y}
  {q:f y=f x} (h:(ap f p)^=q) : ap f p=q^ := (inv_V _)^ @ ap inverse h.

Definition exchange_edges {X Y} (f:X->Y) {x x' y y':X} {p:x=y} {q:x'=y'} {r:x=y'} {s:x'=y}
  {p':f y=f x} {q':f y'=f x'} {r':f y=f x'} {s':f y'=f x}
  (bp:(ap f p)^=p') (bq:(ap f q)^=q') (br:(ap f r)^=s') (bs:(ap f s)^=r')
  (d:PathSquare p q^ r s^) : PathSquare p' q'^ r' s'^ :=
  sq_GGGG (inv_V p') (inv_V q'^) (inv_V r') 1
   (sq_flip_v (map_oriented_square f (conjugate_inverse_edge f bp)
     (conjugate_inverse_edge f bq) (conjugate_inverse_edge f br) (conjugate_inverse_edge f bs) d)).

Local Definition exchange_v_edge {X Y} (f:X->Y) {x x' y:X} {p:x=y} {q:x'=y}
   {p':f y=f x} {q':f y=f x'} (bp:(ap f p)^=p') (bq:(ap f q)^=q') :
   exchange_edges f bp bq bp bq (sq_path 1) = sq_path (concat_pV p' @ (concat_pV q')^).
Proof. destruct bp,bq,p,q. reflexivity. Defined.
Local Definition exchange_h_edge {X Y} (f:X->Y) {x y y':X} {p:x=y} {q:x=y'}
   {p':f y=f x} {q':f y'=f x} (bp:(ap f p)^=p') (bq:(ap f q)^=q') :
   exchange_edges f bp bq bq bp (sq_path (concat_pV p @ (concat_pV q)^)) = sq_path 1.
Proof. destruct bp,bq,p,q. reflexivity. Defined.
Local Definition exchange_switch {X Y} (f:X->Y) {x y:X} {p:x=y} {p':f y=f x} (b:(ap f p)^=p') :
  (exchange_v_edge f b b)^ @ ap (exchange_edges f b b b b) (cap_switch p)
    @ exchange_h_edge f b b = (cap_switch p')^.
Proof. destruct b,p. reflexivity. Defined.

Definition join_exchange_map {A B C D} (f:A->C) (g:B->D)
  := functor_join g f o join_sym A B.
Definition join_exchange_edge {A B C D} (f:A->C) (g:B->D) (a:A) (b:B) :
  (ap (join_exchange_map f g) (jglue a b))^ = jglue (g b) (f a) :=
    ap inverse (ap_compose (join_sym A B) (functor_join g f) (jglue a b)
      @ ap (ap (functor_join g f)) (join_sym_beta_jglue a b)
      @ ap_V (functor_join g f) (jglue b a) @ ap inverse (functor_join_beta_jglue g f b a)) @ inv_V _.

Definition exchange_diamond {A B C D} (f:A->C) (g:B->D) {a a':A} {b b':B}
  : Diamond a a' b b' -> Diamond (g b) (g b') (f a) (f a') :=
  exchange_edges (join_exchange_map f g) (join_exchange_edge f g a b) (join_exchange_edge f g a' b')
    (join_exchange_edge f g a b') (join_exchange_edge f g a' b).
Definition exchange_n {T U} (f:T->U) (e s:T) :
  exchange_diamond f f (diamond_v_sq s e (idpath e))=diamond_h_sq (f s) (f e) 1 :=
  exchange_v_edge (join_exchange_map f f) (join_exchange_edge f f s e) (join_exchange_edge f f e e).
Definition exchange_s {T U} (f:T->U) (e s:T) :
  exchange_diamond f f (diamond_h_sq e s (idpath s))=diamond_v_sq (f e) (f s) 1 :=
  exchange_h_edge (join_exchange_map f f) (join_exchange_edge f f s e) (join_exchange_edge f f s s).

Definition reverse_twist {T} {e s:T} (p:e=s) :
  DPath (fun z=>Diamond e z s z) p (diamond_h_sq s e (idpath e)) (diamond_v_sq e s (idpath s)).
Proof. destruct p. exact (diamond_symm e e)^. Defined.

Definition exchange_twist {T U} (f:T->U) {e s:T} (p:e=s) :
  change_fiber_endpoints (P:=fun z=>Diamond (f e) z (f s) z)
    (exchange_n f e s) (exchange_s f e s)
    (map_fiber_path f (fun z=> @exchange_diamond _ _ _ _ f f s z e z) p (diamond_twist p))
  = reverse_twist (ap f p).
Proof. destruct p. exact (exchange_switch (join_exchange_map f f) (join_exchange_edge f f e e)). Defined.

Local Definition reverse_twist_inverse {T} {e s:T} (p:e=s)
  : reverse_twist p^ = dp_inverse (diamond_twist p).
Proof. destruct p. reflexivity. Defined.
Local Definition br_inverse_merid {A} (a:A) :
  apD (br_diamond A) (merid a)^ = reverse_twist (merid a)^.
Proof.
  exact (dp_apD_V _ _ _ _ @ ap dp_inverse (br_diamond_beta a) @ (reverse_twist_inverse _)^).
Defined.

Definition reversed_suspension {A B} (f:A->B) := susp_neg B o functor_susp f.
Definition reversed_merid {A B} (f:A->B) (a:A) :
  ap (reversed_suspension f) (merid a) = (merid (f a))^ :=
  ap_compose (functor_susp f) (susp_neg B) (merid a)
    @ ap (ap (susp_neg B)) (functor_susp_beta_merid f a)
    @ Susp_rec_beta_merid (f a).

Definition br_diamond_exchange {A B} (f:A->B) (z:Susp A) :
  exchange_diamond (reversed_suspension f) (reversed_suspension f) (br_diamond A z)
      = br_diamond B (reversed_suspension f z).
Proof.
  pose (n:=reversed_suspension f). revert z.
  refine (Susp_ind (fun z=>exchange_diamond n n (br_diamond A z)=br_diamond B (n z))
    (exchange_n n North South) (exchange_s n North South) _).
  intro a. refine (compare_fiber_paths n (fun z=>@exchange_diamond _ _ _ _ n n South z North z)
    (br_diamond A) (br_diamond B) (merid a) _ _ _).
  refine (ap (fun d=>change_fiber_endpoints (P:=diamond_family B) _ _
      (map_fiber_path n (fun z=>@exchange_diamond _ _ _ _ n n South z North z) (merid a) d))
      (br_diamond_beta a) @ exchange_twist n (merid a) @ _).
  unfold n. rewrite reversed_merid. exact (br_inverse_merid _)^.
Defined.

Definition br_negative_exchange (z:Sphere 1) :
  exchange_diamond (negate_susp (Sphere 0) (susp_neg Empty)) (negate_susp (Sphere 0) (susp_neg Empty))
    (br_diamond (Sphere 0) z) = br_diamond (Sphere 0) (negate_susp (Sphere 0) (susp_neg Empty) z)
  := br_diamond_exchange (susp_neg Empty) z.
