(** Swapping equal coordinate blocks is an automorphism of the ordinary
    ranked face structure. The proofs recurse on the block, independently
    of the mesh size and the height of a cochain. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks Geometry.GridDimension
  Carriers.UnitWallCarrier.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Section Blocks.
  Context {A : Type0}.
  Definition split_join_first n m (left : grid_vector A n) (right : grid_vector A m) :
    first_block n m (join_blocks n m left right) = left.
  Proof.
    induction n as [|n IH]; [destruct left; reflexivity|].
    destruct left as [a tail]. exact (ap (fun t => (a,t)) (IH tail)).
  Defined.
  Definition split_join_second n m (left : grid_vector A n) (right : grid_vector A m) :
    second_block n m (join_blocks n m left right) = right.
  Proof.
    induction n as [|n IH]; [reflexivity|]. exact (IH (snd left)).
  Defined.
  Definition rejoin_blocks n m (p : grid_vector A (n+m)) :
    join_blocks n m (first_block n m p) (second_block n m p) = p.
  Proof.
    induction n as [|n IH]; [reflexivity|].
    destruct p as [a tail]. exact (ap (fun t => (a,t)) (IH tail)).
  Defined.
End Blocks.
Definition block_exchange n (p : grid_cell (n+n)) :=
  join_blocks n n (second_block n n p) (first_block n n p).
Definition block_exchange_twice n (p : grid_cell (n+n)) :
  block_exchange n (block_exchange n p) = p.
Proof.
  unfold block_exchange. rewrite split_join_second, split_join_first.
  apply rejoin_blocks.
Defined.
Definition block_exchange_equiv n : grid_cell (n+n) <~> grid_cell (n+n) :=
  Build_Equiv _ _ (block_exchange n) (isequiv_adjointify (block_exchange n)
    (block_exchange n) (block_exchange_twice n) (block_exchange_twice n)).
Definition block_exchange_rank n (p : grid_cell (n+n)) :
  cell_dim (n+n) (block_exchange n p) = cell_dim (n+n) p.
Proof.
  rewrite (block_dimensions n n (block_exchange n p)), (block_dimensions n n p).
  unfold block_exchange. rewrite split_join_second, split_join_first. apply nat_add_comm.
Defined.
Definition join_block_faces n m (x y : grid_cell n) (z t : grid_cell m)
  : face x y -> face z t -> face (join_blocks n m x z) (join_blocks n m y t).
Proof.
  induction n as [|n IH]; intros a b; [exact b|].
  exact (fst a,IH (snd x) (snd y) (snd a) b).
Defined.
Definition block_exchange_face n (p q : grid_cell (n+n)) (f : face p q)
  : face (block_exchange n p) (block_exchange n q) :=
  join_block_faces n n _ _ _ _ (second_block_face n n p q f) (first_block_face n n p q f).
Definition block_exchange_proper n (p q : grid_cell (n+n)) (f : proper_face p q)
  : proper_face (block_exchange n p) (block_exchange n q).
Proof.
  split; [exact (block_exchange_face n p q (fst f))|].
  rewrite (block_exchange_rank n p), (block_exchange_rank n q). exact (snd f).
Defined.
Definition select_axis_equiv side : grid_cell 16 <~> grid_cell 16 :=
  match side with UnitsOnLeft => block_exchange_equiv 8 | UnitsOnRight => equiv_idmap _ end.
Definition select_axis_computes side p : select_axis_equiv side p = select_axis side p.
Proof. destruct side; reflexivity. Defined.
