(** The two-variable recursor as a join of complete row diagrams. *)
From HoTT Require Import Basics Types Cubical.DPath Cubical.PathSquare Homotopy.Join.Core.
From Octonionic Require Import JoinRec2Naturality.
Local Open Scope path_scope.

Definition row_id {A B P} (u:JoinRecData A B P) : JoinRecPath u u
  := Build_JoinRecPath _ _ _ u u (fun _=>1) (fun _=>1) (fun _ _=>equiv_p1_1q 1).

Definition row_path_ind `{Funext} {A B P} (u:JoinRecData A B P)
  (F:forall v, JoinRecPath u v -> Type) (base:F u (row_id u))
  (v:JoinRecData A B P) (h:JoinRecPath u v) : F v h.
Proof.
  destruct u as [l r g], v as [l' r' g'], h as [h k s]. cbn in h,k,s.
  revert g' s. revert r' k. revert l' h.
  srapply (equiv_path_ind (fun t=>equiv_apD10 (fun _:A=>P) l t)).
  srapply (equiv_path_ind (fun t=>equiv_apD10 (fun _:B=>P) r t)).
  srapply (equiv_path_ind (a:=g) (fun t=>
    (equiv_functor_forall_id (fun a => equiv_functor_forall_id
       (fun b => @equiv_p1_1q _ _ _ (g a b) (t a b)))) oE
       (equiv_path_forall11 g t)^-1)).
  exact base.
Defined.

Local Definition row_path0 `{Funext} {A B P} {u v:JoinRecData A B P} (h:JoinRecPath u v)
  : u=v := row_path_ind u (fun w _=>u=w) 1 v h.

Definition row_to_path `{Funext} {A B P} {u v:JoinRecData A B P} (h:JoinRecPath u v)
  : u=v := (row_path0 (row_id u))^ @ row_path0 h.
Definition row_to_path_id `{Funext} {A B P} (u:JoinRecData A B P)
  : row_to_path (row_id u)=1 := concat_Vp _.

Definition rowL {A B C D P} (d:Join2Data A B C D P) (a:A)
  := Build_JoinRecData (jl_l d a) (jl_r d a) (jl_edge d a).
Definition rowR {A B C D P} (d:Join2Data A B C D P) (b:B)
  := Build_JoinRecData (jr_l d b) (jr_r d b) (jr_edge d b).
Definition row_square {A B C D P} (d:Join2Data A B C D P) (a:A) (b:B)
  : JoinRecPath (rowL d a) (rowR d b)
  := Build_JoinRecPath _ _ _ (rowL d a) (rowR d b) (fun c=>jedge_l d c a b)
     (fun e=>jedge_r d e a b) (j_interchange d a b).

Definition evaluate_row_edge {A B P} {u v:JoinRecData A B P} (h:JoinRecPath u v)
  : join_rec u == join_rec v.
Proof.
  refine (Join_ind_FlFr _ _ (hl h) (hr h) _).
  intros a b. lhs napply whiskerR. 1: apply Join_rec_beta_jglue.
  rhs napply whiskerL. 2: apply Join_rec_beta_jglue. exact (hg h a b).
Defined.

Definition row_edges_compute {A B C D P} (d:Join2Data A B C D P) (x:Join A B) (y:Join C D)
  : evaluate_join2 d x y =
    Join_rec (fun a=>join_rec (rowL d a) y) (fun b=>join_rec (rowR d b) y)
       (fun a b=>evaluate_row_edge (row_square d a b) y) x := 1.

Local Definition edge_pasting {X} {a b c d:X} {p p':a=b} {s:b=d}
  {r:a=c} {q q':c=d} (u:p=p') (v:q=q') (k:p'@s=r@q') : p@s=r@q.
Proof. lhs napply whiskerR. 1:exact u. rhs napply whiskerL. 2:exact v. exact k. Defined.

Local Definition homotopy_edge {X Y} (f g:X->Y) {x y} (p:x=y)
  {h:f x=g x} {k:f y=g y} (w:ap f p @ k=h @ ap g p)
  : transport (fun z=>f z=g z) p h=k.
Proof. transport_paths FlFr. exact w. Defined.

Local Definition compare_same_base {I} {F:I->Type} (f g:forall i,F i)
  {x y:I} (p:x=y) (h:f x=g x) (k:f y=g y)
  (r:apD f p @ k=ap (transport F p) h @ apD g p)
  : transport (fun i=>f i=g i) p h=k.
Proof. destruct p. exact (((concat_1p _)^ @ r @ concat_p1 _ @ ap_idmap _)^). Defined.

Local Definition row_identity_cell {X Y} (f:X->Y) {x y} (p:x=y)
  {t:f x=f y} (beta:ap f p=t)
  : homotopy_edge f f p (edge_pasting beta beta (equiv_p1_1q 1))
     = apD (fun z=>idpath (f z)) p.
Proof. destruct beta,p. reflexivity. Defined.

Definition evaluate_row_id {A B P} (u:JoinRecData A B P) (z:Join A B)
  : evaluate_row_edge (row_id u) z = 1.
Proof.
  revert z. refine (Join_ind (fun z=>evaluate_row_edge (row_id u) z=1)
     (fun _=>1) (fun _=>1) _). intros a b.
  refine (compare_same_base (evaluate_row_edge (row_id u)) (fun z=>idpath (join_rec u z))
      (jglue a b) 1 1 _).
  refine (concat_p1 _ @ Join_ind_beta_jglue _ _ _ _ a b @ _ @ (concat_1p _)^).
  exact (row_identity_cell (join_rec u) (jglue a b) (join_rec_beta_jg u a b)).
Defined.

Definition evaluate_row_as_path `{Funext} {A B P} {u v:JoinRecData A B P}
  (h:JoinRecPath u v) (z:Join A B)
  : evaluate_row_edge h z = ap (fun r=>join_rec r z) (row_to_path h).
Proof.
  revert v h. srapply row_path_ind.
  exact (evaluate_row_id u z @ ap (ap (fun r=>join_rec r z)) (row_to_path_id u)^).
Defined.

Definition rows_of_join2 `{Funext} {A B C D P} (d:Join2Data A B C D P)
  : Join A B -> JoinRecData C D P :=
  Join_rec (rowL d) (rowR d) (fun a b=>row_to_path (row_square d a b)).

Definition rows_of_join2_beta `{Funext} {A B C D P} (d:Join2Data A B C D P) (a:A) (b:B)
  : ap (rows_of_join2 d) (jglue a b) = row_to_path (row_square d a b)
  := Join_rec_beta_jglue _ _ (fun x y=>row_to_path (row_square d x y)) a b.

Definition evaluate_by_rows `{Funext} {A B C D P} (d:Join2Data A B C D P)
  (x:Join A B) (y:Join C D) : evaluate_join2 d x y = join_rec (rows_of_join2 d x) y.
Proof.
  revert x. refine (Join_ind_FlFFr (rows_of_join2 d) (fun r=>join_rec r y)
    (fun x=>evaluate_join2 d x y) (fun _=>1) (fun _=>1) _).
  intros a b. apply equiv_p1_1q.
  refine (Join_rec_beta_jglue _ _ _ a b @ evaluate_row_as_path (row_square d a b) y @ _).
  exact (ap (ap (fun r=>join_rec r y)) (rows_of_join2_beta d a b)^).
Defined.

Definition row_swap {A B P} (u:JoinRecData A B P) : JoinRecData B A P :=
  Build_JoinRecData (jr u) (jl u) (fun b a=>(jg u a b)^).

Definition evaluate_row_swap {A B P} (u:JoinRecData A B P) (z:Join B A)
  : join_rec u (join_sym B A z) = join_rec (row_swap u) z.
Proof.
  revert z. refine (Join_ind_FFlFr (join_sym B A) (join_rec u) (join_rec (row_swap u))
    (fun _=>1) (fun _=>1) _).
  intros b a. apply equiv_p1_1q.
  exact (ap (ap (join_rec u)) (join_sym_beta_jglue b a)
      @ ap_V _ _ @ ap inverse (join_rec_beta_jg u a b)
      @ (join_rec_beta_jg (row_swap u) b a)^).
Defined.

Definition reverse_polygon {X} {a b c d:X} {p:a=b} {s:b=d} {r:a=c} {q:c=d}
  (w:p@s=r@q) : q^@r^=s^@p^ := (inv_pp r q)^ @ ap inverse w^ @ inv_pp p s.

Definition row_both_swap {A B P} {u v:JoinRecData A B P} (h:JoinRecPath u v)
  : JoinRecPath (row_swap v) (row_swap u)
  := Build_JoinRecPath _ _ _ (row_swap v) (row_swap u) (fun b=>(hr h b)^) (fun a=>(hl h a)^)
      (fun b a=>reverse_polygon (hg h a b)).

Local Definition reverse_trivial_polygon {X} {a b:X} (p:a=b)
  : reverse_polygon (equiv_p1_1q (idpath p)) = equiv_p1_1q (idpath p^).
Proof. destruct p. reflexivity. Defined.

Definition row_both_swap_id `{Funext} {A B P} (u:JoinRecData A B P)
  : row_both_swap (row_id u) = row_id (row_swap u).
Proof.
  refine (ap (fun k=>Build_JoinRecPath _ _ _ (row_swap u) (row_swap u)
      (fun _=>1) (fun _=>1) k) _).
  funext b a. exact (reverse_trivial_polygon (jg u a b)).
Defined.

Definition row_both_swap_path `{Funext} {A B P} {u v:JoinRecData A B P}
  (h:JoinRecPath u v) : row_to_path (row_both_swap h) = ap row_swap (row_to_path h)^.
Proof.
  revert v h. srapply row_path_ind.
  refine (ap row_to_path (row_both_swap_id u) @ row_to_path_id _ @ _).
  exact (ap (fun p=>ap row_swap p^) (row_to_path_id u)^).
Defined.

Definition swap_join2 {A B C D P} (r:Join2Data A B C D P) : Join2Data B A D C P :=
  Build_Join2Data (jr_r r) (jr_l r) (jl_r r) (jl_l r)
   (fun b d c=>(jr_edge r b c d)^) (fun a d c=>(jl_edge r a c d)^)
   (fun d b a=>(jedge_r r d a b)^) (fun c b a=>(jedge_l r c a b)^)
   (fun b a d c=>reverse_polygon (j_interchange r a b c d)).

Definition rows_swap `{Funext} {A B C D P} (r:Join2Data A B C D P) (x:Join B A)
  : row_swap (rows_of_join2 r (join_sym B A x)) = rows_of_join2 (swap_join2 r) x.
Proof.
  revert x. refine (Join_ind_FFlFr (join_sym B A) (fun x=>row_swap (rows_of_join2 r x))
     (rows_of_join2 (swap_join2 r)) (fun _=>1) (fun _=>1) _).
  intros b a. apply equiv_p1_1q.
  refine (ap (ap (fun x=>row_swap (rows_of_join2 r x))) (join_sym_beta_jglue b a)
     @ ap_compose (rows_of_join2 r) row_swap _ @ _).
  refine (ap (ap row_swap) (ap_V (rows_of_join2 r) (jglue a b)
     @ ap inverse (rows_of_join2_beta r a b)) @ _).
  exact ((row_both_swap_path (row_square r a b))^ @ (rows_of_join2_beta (swap_join2 r) b a)^).
Defined.

Definition evaluate_join2_swap `{Funext} {A B C D P} (r:Join2Data A B C D P)
  (x:Join B A) (y:Join D C)
  : evaluate_join2 r (join_sym B A x) (join_sym D C y) = evaluate_join2 (swap_join2 r) x y
  := evaluate_by_rows r _ _ @ evaluate_row_swap _ _
     @ ap (fun s=>join_rec s y) (rows_swap r x) @ (evaluate_by_rows _ _ _)^.
