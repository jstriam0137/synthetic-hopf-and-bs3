(** A genuine three-sphere source chart for the direct ternary carrier.
    Three copies of the cubical boundary are represented by the same
    ordinary section system used by the accepted construction. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks
  Geometry.GridRegions Geometry.GridRectangles Geometry.GridSphereCharts
  Geometry.GridDimension Geometry.WallUnions Geometry.WallModel
  Geometry.DoubleWallModel Cochains.RegionCovers Cochains.SectionRestriction
  Cochains.SectionHeight Cochains.GradedSections Carriers.OctonionCarrierCore.
From QuaternionicProjectiveStage2 Require Import TripleWallModel.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section TripleGrid.
  Context `{Funext} (n m k top : nat) (bound : n+(m+k) < 17) (X : Type0).
  Local Notation dim := ((n+(m+k))%nat).
  Local Notation F := (@face dim).
  Local Notation proper := (@proper_face dim).
  Local Notation weak := (grid_weaken dim).
  Local Notation rk := (cell_dim dim).
  Local Notation solid := (solid_room proper F weak rk X).
  Local Notation l := (first_block n (m+k)).
  Local Notation middle := (fun p => first_block m k (second_block n (m+k) p)).
  Local Notation r := (fun p => second_block m k (second_block n (m+k) p)).

  Definition triple_middle_face (p q : grid_cell dim) (h : face p q)
    : face (middle p) (middle q)
    := first_block_face m k _ _ (second_block_face n (m+k) _ _ h).
  Definition triple_right_face (p q : grid_cell dim) (h : face p q)
    : face (r p) (r q)
    := second_block_face m k _ _ (second_block_face n (m+k) _ _ h).

  Definition triple_grid_box (lb : grid_box n) (mb : grid_box m) (rb : grid_box k)
    : grid_box dim := join_blocks n (m+k) lb (join_blocks m k mb rb).

  Definition triple_grid_membership (p : grid_cell dim)
    (lb : grid_box n) (mb : grid_box m) (rb : grid_box k)
    : in_box dim p (triple_grid_box lb mb rb) <->
      in_box n (l p) lb * (in_box m (middle p) mb * in_box k (r p) rb).
  Proof.
    split.
    - intro h.
      destruct (fst (join_blocks_membership n (m+k) p lb (join_blocks m k mb rb)) h)
        as [a bc].
      exact (a, fst (join_blocks_membership m k (second_block n (m+k) p) mb rb) bc).
    - intros [a bc].
      apply (snd (join_blocks_membership n (m+k) p lb (join_blocks m k mb rb))).
      exact (a, snd (join_blocks_membership m k (second_block n (m+k) p) mb rb) bc).
  Defined.

  Definition triple_first_facets := coordinate_walls F top n l (first_block_face n (m+k)).
  Definition triple_middle_facets := coordinate_walls F top m middle triple_middle_face.
  Definition triple_last_facets := coordinate_walls F top k r triple_right_face.
  Definition triple_cube_region := grid_box_region dim
    (triple_grid_box (cube_box top n) (cube_box top m) (cube_box top k)).
  Definition triple_boundary_region := wall_region F triple_last_facets
    (wall_region F triple_middle_facets (wall_region F triple_first_facets triple_cube_region)).
  Local Notation ready1 b := (solid_clips proper F weak rk X triple_first_facets b).
  Local Notation ready2 b := (iterated_facet_intersections F triple_middle_facets b (fun c => ready1 c)).

  Definition triple_grid_rectangles :
    iterated_facet_intersections F triple_last_facets triple_cube_region
      (fun b => ready2 b).
  Proof.
    refine (cubical_rectangles F top k (fun b => ready2 b) r triple_right_face
      (fun p => in_box n (l p) (cube_box top n) * in_box m (middle p) (cube_box top m))
      triple_cube_region _ _).
    - intro p; split.
      + intro h. destruct (fst (triple_grid_membership p _ _ _) h) as [a [b c]].
        exact ((a,b),c).
      + intros [[a b] c]. apply (snd (triple_grid_membership p _ _ _)).
        exact (a,(b,c)).
    - intros b rb hr hb.
      refine (cubical_rectangles F top m (fun c => ready1 c) middle triple_middle_face
        (fun p => in_box n (l p) (cube_box top n) * in_box k (r p) rb) b _ _).
      + intro p; split.
        * intro h. destruct (fst (hb p) h) as [[a b'] c]. exact ((a,c),b').
        * intros [[a c] b']. apply (snd (hb p)). exact ((a,b'),c).
      + intros c mb hm hc.
        refine (cubical_rectangles F top n solid l (first_block_face n (m+k))
          (fun p => in_box m (middle p) mb * in_box k (r p) rb) c _ _).
        * intro p; split.
          -- intro h. destruct (fst (hc p) h) as [[a c'] b']. exact ((b',c'),a).
          -- intros [[b' c'] a]. apply (snd (hc p)). exact ((a,c'),b').
        * intros d lb hl hd.
          refine (matched_box_solid dim bound X d (triple_grid_box lb mb rb)
            (join_blocks_valid n (m+k) lb (join_blocks m k mb rb) hl
              (join_blocks_valid m k mb rb hm hr)) _).
          intro p; split.
          -- intro h. destruct (fst (hd p) h) as [[b' c'] a].
             apply (snd (triple_grid_membership p lb mb rb)). exact (a,(b',c')).
          -- intro h. destruct (fst (triple_grid_membership p lb mb rb) h) as [a [b' c']].
             apply (snd (hd p)). exact ((b',c'),a).
  Defined.

  Local Definition two_prepared : ready2 triple_cube_region :=
    iterated_intersections_base F triple_last_facets triple_cube_region
      (fun b => ready2 b) triple_grid_rectangles.

  Definition triple_arrow_chart :
    (cube_suspension n * (cube_suspension m * cube_suspension k) -> X) <~>
    (wall_sphere triple_last_facets -> wall_sphere triple_middle_facets ->
      wall_sphere triple_first_facets -> X).
  Proof.
    refine (equiv_path _ _
      (ap (fun Z : Type0 => Z -> wall_sphere triple_middle_facets ->
        wall_sphere triple_first_facets -> X)
        (coordinate_wall_sphere F top k r triple_right_face)^) oE _).
    refine (equiv_path _ _
      (ap (fun Y : Type0 => cube_suspension k -> Y -> wall_sphere triple_first_facets -> X)
        (coordinate_wall_sphere F top m middle triple_middle_face)^) oE _).
    refine (equiv_path _ _
      (ap (fun Y : Type0 => cube_suspension k -> cube_suspension m -> Y -> X)
        (coordinate_wall_sphere F top n l (first_block_face n (m+k)))^) oE _).
    refine (equiv_adjointify (fun f z y x => f (x,(y,z)))
      (fun g p => g (snd (snd p)) (fst (snd p)) (fst p)) _ _).
    - intro g; reflexivity.
    - intro f; apply path_forall; intros [x [y z]]; reflexivity.
  Defined.

  Definition cube_triple_grid_chart :
    (cube_suspension n * (cube_suspension m * cube_suspension k) -> X) <~>
      region_sections17 proper F weak rk X triple_boundary_region
    := (third_wall_chart proper F weak rk (face_reflexive dim) X
      triple_first_facets triple_middle_facets triple_cube_region two_prepared
      triple_last_facets triple_grid_rectangles).1 oE triple_arrow_chart.
End TripleGrid.

Definition sphere3_triple_grid_chart17 `{Funext} (top : nat) (X : Type0) :
  (Sphere 3 * (Sphere 3 * Sphere 3) -> X) <~>
    region_sections17 (@proper_face 12) (@face 12) (grid_weaken 12) (cell_dim 12) X
      (triple_boundary_region 4 4 4 top).
Proof.
  refine (cube_triple_grid_chart 4 4 4 top (_ : 12 < 17) X oE _).
  exact (equiv_path _ _ (ap (fun A : Type0 => A * (A * A) -> X)
    (cube_suspension_sphere 3)^)).
Defined.

Definition sphere3_triple_grid_chart15 `{Funext} (top : nat) (X : Type0) :
  (Sphere 3 * (Sphere 3 * Sphere 3) -> X) <~>
    cochain15 (@proper_face 12) (@face 12) (grid_weaken 12) (cell_dim 12)
      (region_member (triple_boundary_region 4 4 4 top)) X.
Proof.
  refine (_ oE sphere3_triple_grid_chart17 top X).
  apply (truncate15 (@proper_face 12) (@face 12) (grid_weaken 12)
    (cell_dim 12) (face_reflexive 12)).
  intros p _. exact (lt_leq_lt_trans (grid_dimension_bound 12 p) (_ : 12 < 15)).
Defined.

Definition sphere3_triple_grid_dimension (top : nat) (p : grid_cell 12)
  (h : region_member (triple_boundary_region 4 4 4 top) p)
  : cell_dim 12 p <= 9.
Proof.
  destruct h as [[[cube leftwall] middlewall] rightwall].
  destruct (fst (triple_grid_membership 4 4 4 p
    (cube_box top 4) (cube_box top 4) (cube_box top 4)) cube) as [a [b c]].
  rewrite (block_dimensions 4 8 p),
    (block_dimensions 4 4 (second_block 4 8 p)).
  apply (nat_add_monotone (m:=3) (m':=6)).
  - exact (leq_pred' (coordinate_boundary_dimension (@face 12) top 4
      (first_block 4 8) (first_block_face 4 8) p a leftwall)).
  - apply (nat_add_monotone (m:=3) (m':=3)).
    + exact (leq_pred' (coordinate_boundary_dimension (@face 12) top 4
        (fun s => first_block 4 4 (second_block 4 8 s))
        (triple_middle_face 4 4 4) p b middlewall)).
    + exact (leq_pred' (coordinate_boundary_dimension (@face 12) top 4
        (fun s => second_block 4 4 (second_block 4 8 s))
        (triple_right_face 4 4 4) p c rightwall)).
Defined.

Definition sphere3_triple_grid_chart10 `{Funext} (top : nat) (X : Type0) :
  (Sphere 3 * (Sphere 3 * Sphere 3) -> X) <~>
    cochain10 (@proper_face 12) (@face 12) (grid_weaken 12) (cell_dim 12)
      (region_member (triple_boundary_region 4 4 4 top)) X.
Proof.
  refine (_ oE sphere3_triple_grid_chart17 top X).
  apply (truncate10 (@proper_face 12) (@face 12) (grid_weaken 12)
    (cell_dim 12) (face_reflexive 12)).
  intros p h.
  exact (lt_leq_lt_trans (sphere3_triple_grid_dimension top p h) (_ : 9 < 10)).
Defined.

Definition sphere3_triple_drop15to10 (top : nat) (X : Type0)
  (s : cochain15 (@proper_face 12) (@face 12) (grid_weaken 12) (cell_dim 12)
    (region_member (triple_boundary_region 4 4 4 top)) X)
  : cochain10 (@proper_face 12) (@face 12) (grid_weaken 12) (cell_dim 12)
    (region_member (triple_boundary_region 4 4 4 top)) X
  := s.1.1.1.1.1.

Definition sphere3_triple_chart_drop `{Funext} (top : nat) (X : Type0)
  (f : Sphere 3 * (Sphere 3 * Sphere 3) -> X)
  : sphere3_triple_drop15to10 top X (sphere3_triple_grid_chart15 top X f)
    = sphere3_triple_grid_chart10 top X f := idpath.

Definition sphere3_triple_decoding10 `{Funext} (top : nat) (X : Type0)
  (s : cochain15 (@proper_face 12) (@face 12) (grid_weaken 12) (cell_dim 12)
    (region_member (triple_boundary_region 4 4 4 top)) X)
  : sphere3_triple_grid_chart10 top X ((sphere3_triple_grid_chart15 top X)^-1 s)
    = sphere3_triple_drop15to10 top X s
  := ap (sphere3_triple_drop15to10 top X)
     (eisretr (sphere3_triple_grid_chart15 top X) s).

Print Assumptions sphere3_triple_grid_chart17.
Print Assumptions sphere3_triple_grid_chart15.
Print Assumptions sphere3_triple_grid_chart10.
