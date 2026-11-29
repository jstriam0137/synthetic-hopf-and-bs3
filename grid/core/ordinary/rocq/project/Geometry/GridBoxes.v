(** The face poset of a finite rectangular mesh, using ordinary HoTT
    types for incidence. Vertex coordinates are natural numbers. For scale
    64, vertices from 0 through 128 represent -64 through 64. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Colimits.Pushout.

Local Open Scope nat_scope.
Local Open Scope type_scope.

Definition Segment := nat * Bool.
Definition segment_lo (s : Segment) := fst s.
Definition segment_hi (s : Segment) := if snd s then (fst s).+1 else fst s.
Definition segment_dim (s : Segment) : nat := if snd s then 1 else 0.
Definition Bounds := nat * nat.
Definition span_of (s : Segment) : Bounds := (segment_lo s, segment_hi s).
Definition in_bounds (s : Segment) (r : Bounds) :=
  (fst r <= segment_lo s) * (segment_hi s <= snd r).
Definition segment_face (s t : Segment) := in_bounds s (span_of t).

Definition axis_downward s t r (f : segment_face s t) (h : in_bounds t r)
  : in_bounds s r := (leq_trans (fst h) (fst f), leq_trans (snd f) (snd h)).

Definition axis_dim_mono (s t : Segment) (h : segment_face s t)
  : segment_dim s <= segment_dim t.
Proof.
  destruct s as [x []], t as [y []]; cbn in *; try exact _.
  destruct h as [a b]. exact (Empty_rec (lt_irrefl x (leq_trans b a))).
Defined.

Definition axis_rigid (s t : Segment) (h : segment_face s t)
  (d : segment_dim s = segment_dim t) : s = t.
Proof.
  destruct s as [x []], t as [y []]; cbn in d; try discriminate d.
  all: apply path_prod; [ cbn | reflexivity ]; destruct h as [a b].
  - exact (leq_antisym (leq_pred' b) a).
  - exact (leq_antisym b a).
Defined.

Fixpoint grid_vector (A : Type) (n : nat) : Type :=
  match n with O => Unit | S k => A * grid_vector A k end.
Definition grid_cell := grid_vector Segment.
Definition grid_box := grid_vector Bounds.

Fixpoint cell_span (n : nat) : grid_cell n -> grid_box n :=
  match n with
  | O => fun _ => tt
  | S k => fun s => (span_of (fst s), cell_span k (snd s))
  end.

Fixpoint in_box (n : nat) : grid_cell n -> grid_box n -> Type :=
  match n with
  | O => fun _ _ => Unit
  | S k => fun s r => in_bounds (fst s) (fst r) * in_box k (snd s) (snd r)
  end.

Definition face {n} (s t : grid_cell n) := in_box n s (cell_span n t).

Fixpoint cell_dim (n : nat) : grid_cell n -> nat :=
  match n with
  | O => fun _ => 0
  | S k => fun s => (segment_dim (fst s) + cell_dim k (snd s))%nat
  end.

Definition proper_face {n} (s t : grid_cell n) :=
  face s t * (cell_dim n s < cell_dim n t).

Definition decidable_in_box n (s : grid_cell n) (r : grid_box n)
  : Decidable (in_box n s r).
Proof.
  induction n as [|k IH]; [ exact _ | ].
  change (Decidable (in_bounds (fst s) (fst r) * in_box k (snd s) (snd r))).
  unfold in_bounds. pose (IH (snd s) (snd r)). exact _.
Defined.

Definition decidable_proper_face n (s t : grid_cell n) : Decidable (proper_face s t).
Proof. unfold proper_face, face. pose (decidable_in_box n s (cell_span n t)). exact _. Defined.

Definition box_downward n (s t : grid_cell n) (r : grid_box n)
  : face s t -> in_box n t r -> in_box n s r.
Proof.
  induction n as [|k IH]; intros f h; [ exact tt | ].
  exact (axis_downward _ _ _ (fst f) (fst h), IH _ _ _ (snd f) (snd h)).
Defined.

Definition face_reflexive n (s : grid_cell n) : face s s.
Proof.
  induction n as [|k IH]; [ exact tt | ].
  exact ((leq_refl _,leq_refl _), IH (snd s)).
Defined.

Definition proper_transitive n (s t u : grid_cell n)
  (f : proper_face s t) (g : proper_face t u) : proper_face s u :=
  (box_downward n s t (cell_span n u) (fst f) (fst g), lt_trans (snd f) (snd g)).

Definition face_dim_mono n (s t : grid_cell n) (h : face s t)
  : cell_dim n s <= cell_dim n t.
Proof.
  induction n as [|k IH]; [ exact _ | ].
  exact (nat_add_monotone (axis_dim_mono _ _ (fst h)) (IH _ _ (snd h))).
Defined.

Definition equal_or_proper n (s t : grid_cell n) (h : face s t)
  : (s = t) + proper_face s t.
Proof.
  induction n as [|k IH].
  - left. exact (path_unit s t).
  - destruct s as [a s], t as [b t].
    destruct h as [ab st].
    destruct (leq_dichotomy (segment_dim b) (segment_dim a)) as [same|lt].
    + pose (e := axis_rigid a b ab (leq_antisym (axis_dim_mono a b ab) same)).
      destruct e. destruct (IH s t st) as [e|p].
      * left. exact (ap (fun z => (a,z)) e).
      * right. split; [ exact (ab,st) | ]. cbn.
        exact (nat_add_l_strictly_monotone _ (snd p)).
    + right. split; [ exact (ab,st) | ]. cbn.
      exact (lt_lt_leq_trans (nat_add_r_strictly_monotone (cell_dim k s) lt)
               (nat_add_monotone (leq_refl _) (face_dim_mono k s t st))).
Defined.

(** The closed cell is precisely its top and its strict lower faces. *)
Definition elementary_box_top n (m s : grid_cell n)
  (h : in_box n s (cell_span n m)) : (s = m) + proper_face s m
  := equal_or_proper n s m h.

(** A unit segment never straddles an integer cut. *)
Definition segment_cut (s : Segment) (a k b : nat) (h : in_bounds s (a,b))
  : in_bounds s (a,k) + in_bounds s (k,b).
Proof.
  destruct (leq_dichotomy (segment_hi s) k) as [l|r].
  - exact (inl (fst h, l)).
  - right. split; [ | exact (snd h) ].
    destruct s as [x []]; cbn in *; [ exact (leq_pred' r) | exact (leq_lt r) ].
Defined.

(** Certificates for rectangular subdivisions, including the common plane.
    The last three fields identify the set-theoretic intersection exactly. *)
Record BoxCut {n} (whole left right seam : grid_box n) := {
  cut_cover : forall s, in_box n s whole -> in_box n s left + in_box n s right;
  cut_left : forall s, in_box n s left -> in_box n s whole;
  cut_right : forall s, in_box n s right -> in_box n s whole;
  seam_left : forall s, in_box n s seam -> in_box n s left;
  seam_right : forall s, in_box n s seam -> in_box n s right;
  seam_overlap : forall s, in_box n s left -> in_box n s right -> in_box n s seam
}.

Definition first_axis_cut {n} (r : grid_box n) (a k b : nat)
  (ak : a <= k) (kb : k <= b)
  : @BoxCut (S n) ((a,b),r) ((a,k),r) ((k,b),r) ((k,k),r).
Proof.
  constructor; intros [s ss] [h t].
  - destruct (segment_cut s a k b h) as [l|u].
    + exact (inl (l,t)).
    + exact (inr (u,t)).
  - exact ((fst h,leq_trans (snd h) kb),t).
  - exact ((leq_trans ak (fst h),snd h),t).
  - exact ((leq_trans ak (fst h),snd h),t).
  - exact ((fst h,leq_trans (snd h) kb),t).
  - intros [j _]. exact ((fst j,snd h),t).
Defined.

Definition cylinder_cut {n} {w l r t : grid_box n} (c : BoxCut w l r t) (i : Bounds)
  : @BoxCut (S n) (i,w) (i,l) (i,r) (i,t).
Proof.
  destruct c as [cov il ir tl tr meet].
  constructor; intros [x s] [b h].
  - destruct (cov s h) as [e|e]; [ exact (inl (b,e)) | exact (inr (b,e)) ].
  - exact (b,il s h).
  - exact (b,ir s h).
  - exact (b,tl s h).
  - exact (b,tr s h).
  - intros [_ j]. exact (b,meet s h j).
Defined.

Inductive BoxAssembly (n : nat) : grid_box n -> Type :=
| elementary_assembly : forall s, BoxAssembly n (cell_span n s)
| cut_assembly : forall w l r t, BoxCut w l r t ->
    BoxAssembly n l -> BoxAssembly n r -> BoxAssembly n t -> BoxAssembly n w.

Definition prepend_segment {n} (s : Segment) {r : grid_box n} (p : BoxAssembly n r)
  : BoxAssembly (S n) (span_of s,r).
Proof.
  induction p as [x | w l r t c pl IHl pr IHr pt IHt].
  - exact (elementary_assembly (S n) (s,x)).
  - exact (cut_assembly (S n) _ _ _ _ (cylinder_cut c _) IHl IHr IHt).
Defined.

Definition prepend_interval {n} (a width : nat) {r : grid_box n} (p : BoxAssembly n r)
  : BoxAssembly (S n) ((a,(width+a)%nat),r).
Proof.
  induction width as [|k IH].
  - exact (prepend_segment (a,false) p).
  - pose (last := (k + a)%nat).
    refine (cut_assembly (S n) _ _ _ _ (first_axis_cut r a last (S last)
      (leq_add_l a k) _) IH _ _).
    + exact (prepend_segment (last,true) p).
    + exact (prepend_segment (last,false) p).
Defined.

Fixpoint valid_box (n : nat) : grid_box n -> Type :=
  match n with O => fun _ => Unit | S k => fun r => (fst (fst r) <= snd (fst r)) * valid_box k (snd r) end.

Definition assemble_box n (r : grid_box n) (v : valid_box n r) : BoxAssembly n r.
Proof.
  induction n as [|k IH].
  - destruct r. exact (elementary_assembly 0 tt).
  - destruct r as [[a b] tail], v as [ab vt].
    change (a <= b) in ab. rewrite <- (nat_add_sub_l_cancel ab).
    exact (prepend_interval a (b-a)%nat (IH tail vt)).
Defined.

Definition box_vertex n (r : grid_box n) := {s : grid_cell n & in_box n s r * (cell_dim n s = 0%nat)}.

Definition closed_cell_vertex n (s : grid_cell n) : box_vertex n (cell_span n s).
Proof.
  induction n as [|k IH].
  - exact (tt; (tt,idpath)).
  - destruct s as [[a b] tail], (IH tail) as [v [f dim]].
    exists ((a,false),v). split; [ | exact dim ].
    split; [ | exact f ]. split; [ exact (leq_refl _) | ].
    destruct b; cbn; exact _.
Defined.

Definition assembly_vertex n (r : grid_box n) (d : BoxAssembly n r) : box_vertex n r.
Proof.
  induction d as [s | w l r t c _ IHl _ IHr _ IHt].
  - apply closed_cell_vertex.
  - destruct IHl as [v [h z]]. exact (v; (@cut_left _ _ _ _ _ c v h,z)).
Defined.

Section ContractibleSolidBoxes.
  Context {n : nat} (realize_box : grid_box n -> Type)
    (closed_cell_contr : forall s, Contr (realize_box (cell_span n s)))
    (seam_l : forall {w l r t}, BoxCut w l r t -> realize_box t -> realize_box l)
    (seam_r : forall {w l r t}, BoxCut w l r t -> realize_box t -> realize_box r)
    (cut_excision : forall {w l r t} (c : BoxCut w l r t),
       realize_box w <~> Pushout (seam_l c) (seam_r c)).

  Definition solid_box_contr (r : grid_box n) (v : valid_box n r) : Contr (realize_box r).
  Proof.
    pose (d := assemble_box n r v). clearbody d. clear v.
    induction d as [s | w l r t c _ IHl _ IHr _ IHt].
    - apply closed_cell_contr.
    - refine (contr_equiv' _ (@cut_excision w l r t c)^-1%equiv).
  Defined.
End ContractibleSolidBoxes.
