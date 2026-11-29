(** Every compatible intersection of coordinate walls of a cube is
    again a nonempty rectangle. Induction on the coordinates avoids
    enumerating the three choices at each coordinate of a large cube. *)
From HoTT Require Import Basics Types Spaces.List.Core Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.WallUnions.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Local Definition segment_bounds (s : Segment) : segment_lo s <= segment_hi s.
Proof. destruct s as [n []]; cbn; exact _. Defined.

Section Cube.
  Context {C:Type0} (F:C->C->Type0) (top:nat).
  Local Notation edge := (S top).
  Local Notation R := (DecidableRegion F).
  Local Notation Fac := (DisjointRegionPair F).
  Definition edge_wall (a:C->Segment) (sub:forall p q,F p q->segment_face (a p) (a q))
    (high:Bool) : R.
  Proof.
    refine (@Build_DecidableRegion C F (fun p=>if high then edge<=segment_lo (a p)
      else segment_hi (a p)<=0) _ _ _).
    - intro p. destruct high; exact _.
    - intros p q h. destruct high; intro w.
      + exact (leq_trans w (fst (sub p q h))).
      + exact (leq_trans (snd (sub p q h)) w).
  Defined.
  Definition coordinate_wall (a:C->Segment) (sub:forall p q,F p q->segment_face (a p) (a q)) : Fac.
  Proof.
    refine (Build_DisjointRegionPair F (edge_wall a sub false) (edge_wall a sub true) _).
    intros p l h. exact (not_lt_zero_r _ (leq_trans (leq_trans h (segment_bounds (a p))) l)).
  Defined.
  Fixpoint cube_box (n:nat) : grid_box n :=
    match n with O=>tt | S d=>((0,edge),cube_box d) end.
  Definition respects (n:nat) (a:C->grid_cell n) := forall p q,F p q->face (a p) (a q).
  Fixpoint coordinate_walls (n:nat) : forall a:C->grid_cell n, respects n a -> list Fac :=
    match n as d return forall a:C->grid_cell d,respects d a->list Fac with
    | O=>fun _ _=>nil
    | S d=>fun a f=>cons (coordinate_wall (fun p=>fst (a p)) (fun p q h=>fst (f p q h)))
          (coordinate_walls d (fun p=>snd (a p)) (fun p q h=>snd (f p q h)))
    end.
  Local Definition matches (b:R) (P:C->Type0) := forall p,region_member b p <-> P p.

  Definition cubical_rectangles (n:nat) (P:R->Type0) : forall (a:C->grid_cell n) (f:respects n a)
    (prefix:C->Type0) (b:R) (hb:matches b (fun p=>prefix p * in_box n (a p) (cube_box n))),
    (forall d r,valid_box n r->matches d (fun p=>prefix p * in_box n (a p) r)->P d) ->
    iterated_facet_intersections F (coordinate_walls n a f) b P.
  Proof.
    induction n as [|n IH]; intros a f prefix b hb test.
    - exact (test b tt tt hb).
    - pose (t:=fun p=>snd (a p)).
      pose (ft:=fun p q (h:F p q)=>snd (f p q h) : face (t p) (t q)).
      assert (go:forall d (r:Bounds),fst r<=snd r ->
        matches d (fun p=>(prefix p * in_bounds (fst (a p)) r) * in_box n (t p) (cube_box n)) ->
        iterated_facet_intersections F (coordinate_walls n t ft) d P).
      { intros d r hr hd. refine (IH t ft _ d hd _).
        intros e suffix hs he. apply (test e (r,suffix) (hr,hs)).
        intro p. split.
        - intro x. destruct (fst (he p) x) as [[v w] z]. exact (v,(w,z)).
        - intros [v [w z]]. exact (snd (he p) ((v,w),z)). }
      split.
      + apply (go b (0,edge) (leq_zero_l _)). intro p. split.
        * intro x. destruct (fst (hb p) x) as [v [w z]]. exact ((v,w),z).
        * intros [[v w] z]. exact (snd (hb p) (v,(w,z))).
      + split.
        * apply (go _ (0,0) (leq_refl _)). intro p. split.
          -- intros [x l]. destruct (fst (hb p) x) as [v [[low high] z]]. exact ((v,(low,l)),z).
          -- intros [[v [low l]] z]. exact (snd (hb p) (v,((low,leq_trans l (leq_zero_l edge)),z)),l).
        * apply (go _ (edge,edge) (leq_refl _)). intro p. split.
          -- intros [x h]. destruct (fst (hb p) x) as [v [[low high] z]]. exact ((v,(h,high)),z).
          -- intros [[v [h high]] z]. exact (snd (hb p) (v,((leq_zero_l _,high),z)),h).
  Defined.

  Definition consecutive_clips (l r:list Fac) (P:R->Type0) : forall b,
    iterated_facet_intersections F (app l r) b P -> iterated_facet_intersections F l b (fun d=>iterated_facet_intersections F r d P).
  Proof.
    induction l as [|f l IH]; intros b h; [exact h|].
    exact (IH b (fst h),(IH _ (fst (snd h)),IH _ (snd (snd h)))).
  Defined.
End Cube.
