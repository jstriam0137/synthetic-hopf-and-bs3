(** Finite vertices for arbitrary-dimensional product grids.  Search is
    structural in the number of coordinates; no mesh is enumerated. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridCharts.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Fixpoint grid_vertex (n : nat) : grid_cell n -> grid_vector nat n -> Type0 :=
  match n with
  | 0 => fun _ _ => Unit
  | S k => fun p v =>
      ((segment_lo (fst p) <= fst v) * (fst v <= segment_hi (fst p))) *
      grid_vertex k (snd p) (snd v)
  end.

Fixpoint grid_corner (n : nat) : grid_cell n -> grid_vector Bool n -> grid_vector nat n :=
  match n with
  | 0 => fun _ _ => tt
  | S k => fun p flags =>
      ((if fst flags then segment_hi (fst p) else segment_lo (fst p)),
       grid_corner k (snd p) (snd flags))
  end.

Fixpoint grid_lower (n : nat) : grid_cell n -> grid_vector nat n :=
  match n with
  | 0 => fun _ => tt
  | S k => fun p => (segment_lo (fst p),grid_lower k (snd p))
  end.

Definition grid_corner_is_vertex n (p : grid_cell n) flags
  : grid_vertex n p (grid_corner n p flags).
Proof.
  revert p flags; induction n as [|n IH]; intros p flags.
  - exact tt.
  - split; [|exact (IH (snd p) (snd flags))].
    cbn [grid_corner fst].
    destruct (fst flags); split; apply segment_bounds || apply leq_refl.
Defined.

Definition grid_lower_is_vertex n (p : grid_cell n)
  : grid_vertex n p (grid_lower n p).
Proof.
  revert p; induction n as [|n IH]; intro p.
  - exact tt.
  - exact ((leq_refl _,segment_bounds _),IH (snd p)).
Defined.

Definition grid_face_vertex n (p q : grid_cell n) (f : face p q)
  v (h : grid_vertex n p v) : grid_vertex n q v.
Proof.
  revert p q f v h; induction n as [|n IH]; intros p q f v h.
  - exact tt.
  - exact ((leq_trans (fst (fst f)) (fst (fst h)),
       leq_trans (snd (fst h)) (snd (fst f))),
       IH (snd p) (snd q) (snd f) (snd v) (snd h)).
Defined.

Definition grid_vertex_is_corner n (p : grid_cell n) v (h : grid_vertex n p v)
  : {flags : grid_vector Bool n & grid_corner n p flags = v}.
Proof.
  revert p v h; induction n as [|n IH]; intros p v h.
  - destruct v; exact (tt;idpath).
  - destruct p as [p ps], v as [v vs], h as [h hs].
    destruct (GridCharts.endpoint_choice p v h) as [b e].
    destruct (IH ps vs hs) as [flags ef].
    exists (b,flags). exact (ap011 pair e ef).
Defined.

Fixpoint grid_decide_corners (n : nat) :
  forall (P : grid_vector Bool n -> Type0), (forall f, Decidable (P f)) ->
    Decidable (forall f, P f).
Proof.
  destruct n as [|n]; intros P d.
  - destruct (d tt) as [yes|no].
    + left. intros []; exact yes.
    + right. intro h. exact (no (h tt)).
  - destruct (grid_decide_corners n (fun f => P (true,f)) (fun f => d (true,f)))
      as [yes|no].
    2: { right. intro h. exact (no (fun f => h (true,f))). }
    destruct (grid_decide_corners n (fun f => P (false,f)) (fun f => d (false,f)))
      as [yes'|no].
    + left. intros [[] f]; [exact (yes f)|exact (yes' f)].
    + right. intro h. exact (no (fun f => h (false,f))).
Defined.

Definition grid_decide_vertices n (p : grid_cell n)
  (P : grid_vector nat n -> Type0) (d : forall v, Decidable (P v))
  : Decidable (forall v, grid_vertex n p v -> P v).
Proof.
  destruct (grid_decide_corners n (fun f => P (grid_corner n p f))
    (fun f => d (grid_corner n p f))) as [yes|no].
  - left. intros v h. destruct (grid_vertex_is_corner n p v h) as [f e].
    exact (transport P e (yes f)).
  - right. intro h. apply no. intro f.
    exact (h (grid_corner n p f) (grid_corner_is_vertex n p f)).
Defined.

Print Assumptions grid_decide_vertices.
