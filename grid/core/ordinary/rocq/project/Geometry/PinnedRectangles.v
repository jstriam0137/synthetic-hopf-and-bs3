(** A uniform free/fixed coordinate pattern. Arbitrarily many pinned
    coordinates are handled by the same induction as free coordinates. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.WallUnions
  Geometry.GridRectangles Geometry.WallModel Geometry.GridSphereCharts.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Inductive GridAxisMode : Type0 := FreeAxis | FixedAxis (point : nat).
Definition GridAxisPattern n := grid_vector GridAxisMode n.

Definition pattern_bounds top (mode : GridAxisMode) : Bounds :=
  match mode with FreeAxis => (0,S top) | FixedAxis p => (p,p) end.
Fixpoint pattern_box top n : GridAxisPattern n -> grid_box n :=
  match n with
  | O => fun _ => tt
  | S k => fun modes => (pattern_bounds top (fst modes),pattern_box top k (snd modes))
  end.
Fixpoint pattern_dimension n : GridAxisPattern n -> nat :=
  match n with
  | O => fun _ => 0
  | S k => fun modes => match fst modes with
      | FreeAxis => S (pattern_dimension k (snd modes))
      | FixedAxis _ => pattern_dimension k (snd modes)
      end
  end.

Definition pattern_box_valid top n (modes : GridAxisPattern n)
  : valid_box n (pattern_box top n modes).
Proof.
  induction n as [|n IH]; [exact tt|]. destruct modes as [mode tail].
  split; [|exact (IH tail)]. destruct mode; exact _.
Defined.

Section Patterns.
  Context {C : Type0} (F : C -> C -> Type0) (top : nat).
  Local Notation Reg := (DecidableRegion F).
  Fixpoint pattern_walls n : GridAxisPattern n ->
    forall a : C -> grid_cell n, respects F n a -> list (DisjointRegionPair F) :=
    match n with
    | O => fun _ _ _ => nil
    | S k => fun modes a f =>
        let tail := pattern_walls k (snd modes) (fun p => snd (a p))
          (fun p q h => snd (f p q h)) in
        match fst modes with
        | FreeAxis => cons (coordinate_wall F top (fun p => fst (a p))
            (fun p q h => fst (f p q h))) tail
        | FixedAxis _ => tail
        end
    end.

  Definition pattern_sphere n : forall (modes : GridAxisPattern n)
    (a : C -> grid_cell n) (f : respects F n a),
    wall_sphere (pattern_walls n modes a f) = cube_suspension (pattern_dimension n modes).
  Proof.
    induction n as [|n IH]; intros modes a f; [reflexivity|].
    destruct modes as [mode tail]. destruct mode.
    - exact (ap Susp (IH tail (fun p => snd (a p)) (fun p q h => snd (f p q h)))).
    - exact (IH tail (fun p => snd (a p)) (fun p q h => snd (f p q h))).
  Defined.

  Local Definition matches (b : Reg) (P : C -> Type0) := forall p, region_member b p <-> P p.
  Definition pattern_rectangles n (P : Reg -> Type0) : forall (modes : GridAxisPattern n)
    (a : C -> grid_cell n) (f : respects F n a) (prefix : C -> Type0) (b : Reg),
    matches b (fun p => prefix p * in_box n (a p) (pattern_box top n modes)) ->
    (forall d r, valid_box n r -> matches d (fun p => prefix p * in_box n (a p) r) -> P d) ->
    iterated_facet_intersections F (pattern_walls n modes a f) b P.
  Proof.
    induction n as [|n IH]; intros modes a f prefix b hb test.
    - exact (test b tt tt hb).
    - destruct modes as [mode modes].
      pose (t := fun p => snd (a p)).
      pose (ft := fun p q (h : F p q) => snd (f p q h) : face (t p) (t q)).
      assert (go : forall d (r : Bounds), fst r <= snd r ->
        matches d (fun p => (prefix p * in_bounds (fst (a p)) r) *
          in_box n (t p) (pattern_box top n modes)) ->
        iterated_facet_intersections F (pattern_walls n modes t ft) d P).
      { intros d r hr hd. refine (IH modes t ft _ d hd _).
        intros e suffix hs he. apply (test e (r,suffix) (hr,hs)).
        intro p. split.
        - intro x. destruct (fst (he p) x) as [[v w] z]. exact (v,(w,z)).
        - intros [v [w z]]. exact (snd (he p) ((v,w),z)). }
      destruct mode as [|point].
      + split.
        * apply (go b (0,S top) (leq_zero_l _)). intro p. split.
          -- intro x. destruct (fst (hb p) x) as [v [w z]]. exact ((v,w),z).
          -- intros [[v w] z]. exact (snd (hb p) (v,(w,z))).
        * split.
          -- apply (go _ (0,0) (leq_refl _)). intro p. split.
             ++ intros [x l]. destruct (fst (hb p) x) as [v [[low high] z]]. exact ((v,(low,l)),z).
             ++ intros [[v [low l]] z]. exact (snd (hb p) (v,((low,leq_trans l (leq_zero_l _)),z)),l).
          -- apply (go _ (S top,S top) (leq_refl _)). intro p. split.
             ++ intros [x h]. destruct (fst (hb p) x) as [v [[low high] z]]. exact ((v,(h,high)),z).
             ++ intros [[v [h high]] z]. exact (snd (hb p) (v,((leq_zero_l _,high),z)),h).
      + apply (go b (point,point) (leq_refl _)). intro p. split.
        * intro x. destruct (fst (hb p) x) as [v [w z]]. exact ((v,w),z).
        * intros [[v w] z]. exact (snd (hb p) (v,(w,z))).
  Defined.
End Patterns.

