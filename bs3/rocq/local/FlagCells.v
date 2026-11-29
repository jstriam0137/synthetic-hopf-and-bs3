From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces Require Import Circle Spheres TwoSphere.
From HoTT.Homotopy Require Import Join Suspension.
Local Open Scope path_scope.

(** Mapping out of a two-dimensional flag complex. The three endpoint
    equalities allow the directed edges of a flag to be supplied as tables.
    The boundary loop traverses the two short edges followed by the long
    edge in reverse. A filling is attached by an ordinary homotopy pushout. *)

(** A finite flag complex has ordered flag edges and ordered flag triangles. *)
Record FlagPresentation := {
  flag_vertex : Type;
  flag_edge : Type;
  flag_src : flag_edge -> flag_vertex;
  flag_tgt : flag_edge -> flag_vertex;
  flag_triangle : Type;
  flag_first : flag_triangle -> flag_edge;
  flag_last : flag_triangle -> flag_edge;
  flag_long : flag_triangle -> flag_edge;
  flag_01 : forall q, flag_src (flag_first q) = flag_src (flag_long q);
  flag_12 : forall q, flag_tgt (flag_first q) = flag_src (flag_last q);
  flag_23 : forall q, flag_tgt (flag_last q) = flag_tgt (flag_long q)
}.

Local Definition flag_graph P := Coeq (flag_src P) (flag_tgt P).

Local Definition flag_word P (q : flag_triangle P) : @coeq _ _ (flag_src P) (flag_tgt P) (flag_src P (flag_first P q)) =
 @coeq _ _ (flag_src P) (flag_tgt P) (flag_src P (flag_first P q)) :=
 cglue (flag_first P q) @ ap coeq (flag_12 P q) @ cglue (flag_last P q)
 @ ap coeq (flag_23 P q) @ (cglue (flag_long P q))^ @ (ap coeq (flag_01 P q))^.

Local Definition boundary_loop P (d : flag_triangle P * Circle) : flag_graph P :=
 Circle_rec (flag_graph P) _ (flag_word P (fst d)) (snd d).

Definition flag_realization P := Pushout (boundary_loop P) (@fst (flag_triangle P) Circle).

Local Definition free_loop_null {Y : Type} (x : Y) (p : x=x) :
 {y : Y & @exist Y (fun y => y=y) x p = (y;1)} <~> (p=1).
Proof.
 refine (_ oE equiv_functor_sigma_id (fun y => (equiv_path_sigma (fun y : Y => y=y) _ _)^-1)).
 refine (_ oE (equiv_sigma_assoc' (fun y => x=y) (fun y r => transport (fun y : Y => y=y) r p = idpath y))).
 exact (equiv_contr_sigma (fun r : {y : Y & x=y} => transport (fun y : Y => y=y) r.2 p = idpath r.1)).
Defined.

Local Definition contr_null_loop `{Funext} {Y : Type} (h : Circle -> Y) :
 {y : Y & forall t, h t = y} <~> (ap h loop = 1).
Proof.
  refine (_ oE equiv_functor_sigma_id (fun y => equiv_path_forall h (const y))).
  refine (_ oE equiv_functor_sigma_id (fun y => equiv_ap ((equiv_Circle_rec Y)^-1) _ _)).
  refine (free_loop_null (h Circle.base) (ap h loop) oE _).
  apply equiv_functor_sigma_id. intro y.
  apply equiv_concat_r. exact (ap (exist (fun y : Y => y=y) y) (ap_const loop y)).
Defined.

Definition flag_graph_charts `{Funext} (P : FlagPresentation) (Y : Type) :
  (flag_realization P -> Y) <~> {h : flag_graph P -> Y & forall f, ap h (flag_word P f) = 1}.
Proof.
  refine (_ oE equiv_pushout_unrec _ _ Y).
  refine (_ oE (equiv_sigma_prod _)^-1).
  apply equiv_functor_sigma_id. intro h.
  refine (_ oE equiv_functor_sigma_id (fun k => (equiv_prod_ind _)^-1)).
  refine (_ oE equiv_sig_coind (fun _ : flag_triangle P => Y)
    (fun f v => forall t, h (boundary_loop P (f,t)) = v)).
  apply equiv_functor_forall_id. intro f.
  refine (_ oE contr_null_loop (fun t => h (boundary_loop P (f,t)))).
  apply equiv_concat_l. symmetry.
  refine (ap_compose (fun t => boundary_loop P (f,t)) h loop @ _).
  exact (ap (ap h) (Circle_rec_beta_loop _ _ _)).
Defined.

Definition edge_values P {Y} (v : flag_vertex P -> Y) :=
  forall e, v (flag_src P e) = v (flag_tgt P e).

Definition triangle_word P {Y} (v : flag_vertex P -> Y) (h : edge_values P v) (f : flag_triangle P) :=
  h (flag_first P f) @ ap v (flag_12 P f) @ h (flag_last P f)
  @ ap v (flag_23 P f) @ (h (flag_long P f))^ @ (ap v (flag_01 P f))^.

Definition flag_cells P Y :=
  {v : flag_vertex P -> Y & { h : edge_values P v & forall f, triangle_word P v h f = 1 }}.

Local Definition rec_word P {Y} (v : flag_vertex P -> Y) h f :
 ap (Coeq_rec Y v h) (flag_word P f) = triangle_word P v h f.
Proof.
  unfold flag_word, triangle_word.
  rewrite !ap_pp, !ap_V, !Coeq_rec_beta_cglue.
  rewrite <- !ap_compose. reflexivity.
Defined.

Definition flag_cells_equiv `{Funext} P Y : (flag_realization P -> Y) <~> flag_cells P Y.
Proof.
  refine (_ oE flag_graph_charts P Y).
  refine (_ oE (equiv_functor_sigma_pb (equiv_Coeq_rec _ _ Y))^-1).
  refine ((equiv_sigma_assoc' (edge_values P) (fun v h => forall f, triangle_word P v h f = 1%path))^-1 oE _).
  apply equiv_functor_sigma_id. intros [v h].
  apply equiv_functor_forall_id. intro f. exact (equiv_concat_l (rec_word P v h f)^ _).
Defined.

(** Attaching two disjoint collections of cells at once is equivalent to
    attaching them consecutively. This lets us reserve one face for last. *)
Section SeparateCells.
  Context {A B C D Z : Type} (f : A -> Z) (g : A -> B) (h : C -> Z) (k : C -> D).
  Local Definition combined_left (x : A+C) : Z := match x with inl a => f a | inr c => h c end.
  Local Definition combined_right (x : A+C) : B+D :=
    match x with inl a => inl (g a) | inr c => inr (k c) end.
  Local Definition together := Pushout combined_left combined_right.
  Local Definition apart := Pushout (pushl' f g o h) k.
  Local Definition separate : together -> apart.
  Proof.
    snapply Pushout_rec.
    - exact (pushl o pushl).
    - intros [b|d]; [ exact (pushl (pushr b)) | exact (pushr d) ].
    - intros [a|c]; [ exact (ap pushl (pglue a)) | exact (pglue c) ].
  Defined.
  Local Definition combine_inner : Pushout f g -> together.
  Proof.
    refine (Pushout_rec together (pushl' combined_left combined_right) (pushr' combined_left combined_right o inl) _). intro a. exact (pglue (inl a)).
  Defined.
  Local Definition combine : apart -> together :=
    @Pushout_rec _ _ _ (pushl' f g o h) k together combine_inner (pushr' combined_left combined_right o inr) (fun c => pglue (inr c)).
  Local Definition combine_separate : combine o separate == idmap.
  Proof.
    snapply Pushout_ind; try reflexivity.
    - intros []; reflexivity.
    - intros [a|c]; cbn beta iota; refine (@transport_paths_FlFr _ _ (combine o separate) idmap _ _ _ _ @ _); apply moveR_Vp_p_inv; apply equiv_p1_1q; rewrite ap_idmap;
        rewrite (ap_compose separate combine); unfold separate; rewrite Pushout_rec_beta_pglue.
      + refine ((ap_compose (pushl' (pushl' f g o h) k) combine (pglue a))^ @ _).
        change (ap combine_inner (pglue a) = pglue (inl a)).
        exact (@Pushout_rec_beta_pglue _ _ _ f g together (pushl' combined_left combined_right) (pushr' combined_left combined_right o inl) (fun a => pglue' combined_left combined_right (inl a)) a).
      + exact (@Pushout_rec_beta_pglue _ _ _ (pushl' f g o h) k together combine_inner (pushr' combined_left combined_right o inr) (fun c => pglue' combined_left combined_right (inr c)) c).
  Defined.
  Local Definition separate_combine : separate o combine == idmap.
  Proof.
    snapply Pushout_ind.
    - snapply Pushout_ind; try reflexivity.
      intro a. refine (@transport_paths_FlFr _ _ (separate o combine_inner) (pushl' (pushl' f g o h) k) _ _ _ _ @ _). apply moveR_Vp_p_inv, equiv_p1_1q.
      change (ap (separate o combine_inner) (pglue a) = ap pushl (pglue a)).
      rewrite (ap_compose combine_inner separate). unfold combine_inner. rewrite Pushout_rec_beta_pglue.
      unfold separate. exact (Pushout_rec_beta_pglue apart _ _ _ (inl a)).
    - reflexivity.
    - intro c. cbn beta iota. refine (@transport_paths_FlFr _ _ (separate o combine) idmap _ _ _ _ @ _). apply moveR_Vp_p_inv. apply equiv_p1_1q.
      rewrite ap_idmap, (ap_compose combine separate). refine (ap (ap separate) (@Pushout_rec_beta_pglue _ _ _ (pushl' f g o h) k together combine_inner (pushr' combined_left combined_right o inr) (fun c => pglue' combined_left combined_right (inr c)) c) @ _).
      unfold separate. exact (Pushout_rec_beta_pglue apart _ _ _ (inr c)).
  Defined.
  Definition equiv_separate_cells : together <~> apart :=
    equiv_adjointify separate combine separate_combine combine_separate.
End SeparateCells.

Definition chart_eval `{Funext} P Y (h:flag_realization P -> Y) (x:flag_vertex P) :
  (flag_cells_equiv P Y h).1 x = h (pushl (coeq x)) := 1.

Local Definition triangle_relation {X} {a b c : X} (p:a=b) (q:b=c) (r:a=c) :=
 (((((p @ 1) @ q) @ 1) @ r^) @ 1) = 1.

(** After all other edges of a triangle have become identities, its word
    contains just the remaining edge or its inverse. Its fiber over the
    identity is contractible, so both the edge and its filling can be erased. *)
Local Definition reduced_word {X} {a:X} (slot : Bool+Unit) (p:a=a) :=
 match slot with
 | inl true => (((((p @ 1) @ 1) @ 1) @ 1) @ 1)
 | inl false => (((((1 @ 1) @ p) @ 1) @ 1) @ 1)
 | inr _ => (((((1 @ 1) @ 1) @ 1) @ p^) @ 1)
 end.
Local Definition reduced_word_equiv {X} {a:X} (s : Bool+Unit) : IsEquiv (@reduced_word X a s).
Proof.
 destruct s as [[|]|[]]; cbn.
 - apply (isequiv_homotopic idmap). intro p. unfold reduced_word. repeat rewrite concat_p1. repeat rewrite concat_1p. reflexivity.
 - apply (isequiv_homotopic idmap). intro p. unfold reduced_word. repeat rewrite concat_p1. repeat rewrite concat_1p. reflexivity.
 - apply (isequiv_homotopic inverse). intro p. unfold reduced_word. repeat rewrite concat_p1. repeat rewrite concat_1p. reflexivity.
Defined.
Definition erase_triangle_edge {X} {a:X} (s : Bool+Unit)
  (P : forall p:a=a, reduced_word s p = 1 -> Type)
  (d : P 1 (match s as s' return reduced_word s' (idpath a) = 1 with
                 inl true | inl false | inr _ => idpath end)) :
  forall p t, P p t.
Proof.
  intros p t. pose (H := reduced_word_equiv (a:=a) s).
  assert (c : Contr (hfiber (@reduced_word X a s) 1)) by apply _.
  destruct s as [[|]|[]].
  all: refine (transport (fun z => P z.1 z.2) (@path_contr _ c (1;1) (p;t)) d).
Defined.
