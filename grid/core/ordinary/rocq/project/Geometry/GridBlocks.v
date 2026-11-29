(** Structural operations on two blocks of grid coordinates. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Fixpoint join_blocks {A : Type} (n m : nat)
  : grid_vector A n -> grid_vector A m -> grid_vector A (n+m) :=
  match n with O => fun _ r => r | S k => fun l r => (fst l,join_blocks k m (snd l) r) end.
Fixpoint first_block {A : Type} (n m : nat) : grid_vector A (n+m) -> grid_vector A n :=
  match n with O => fun _ => tt | S k => fun p => (fst p,first_block k m (snd p)) end.
Fixpoint second_block {A : Type} (n m : nat) : grid_vector A (n+m) -> grid_vector A m :=
  match n with O => idmap | S k => fun p => second_block k m (snd p) end.

Definition first_block_face n m (p q : grid_cell (n+m)) (h : face p q)
  : face (first_block n m p) (first_block n m q).
Proof. induction n as [|k IH]; [exact tt|]. exact (fst h,IH _ _ (snd h)). Defined.
Definition second_block_face n m (p q : grid_cell (n+m)) (h : face p q)
  : face (second_block n m p) (second_block n m q).
Proof. induction n as [|k IH]; [exact h|]. exact (IH _ _ (snd h)). Defined.

Definition join_blocks_valid n m (r : grid_box n) (s : grid_box m)
  : valid_box n r -> valid_box m s -> valid_box (n+m) (join_blocks n m r s).
Proof.
  induction n as [|k IH]; intros hr hs; [exact hs|].
  exact (fst hr,IH (snd r) (snd hr) hs).
Defined.

Definition join_blocks_membership n m (p : grid_cell (n+m)) (r : grid_box n) (s : grid_box m)
  : in_box (n+m) p (join_blocks n m r s) <->
    in_box n (first_block n m p) r * in_box m (second_block n m p) s.
Proof.
  induction n as [|k IH]; cbn.
  - split; [intro h; exact (tt,h)|intro h; exact (snd h)].
  - split.
    + intros [h t]. destruct (fst (IH (snd p) (snd r)) t) as [a b]. exact ((h,a),b).
    + intros [[h a] b]. exact (h,snd (IH (snd p) (snd r)) (a,b)).
Defined.
