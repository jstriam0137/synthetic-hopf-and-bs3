(** Sphere and product charts with arbitrary pinned coordinates. The
    wall/suspension construction is shared by every dimension pattern. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.SectionRestriction Cochains.RegionCovers
  Geometry.GridRegions Geometry.GridRectangles Geometry.GridBlocks Geometry.GridSphereCharts
  Geometry.WallUnions Geometry.WallModel Geometry.DoubleWallModel
  Homotopy.GridChartNormalization Geometry.PinnedRectangles.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Sphere.
  Context `{Funext} (n top : nat) (modes : GridAxisPattern n) (bound : (n < 17)%nat) (X : Type0).
  Local Notation F := (@face n).
  Local Notation proper := (@proper_face n).
  Local Notation weak := (grid_weaken n).
  Local Notation k := (cell_dim n).
  Local Notation solid := (solid_room proper F weak k X).
  Definition pinned_cube_region := grid_box_region n (pattern_box top n modes).
  Definition pinned_cube_facets := pattern_walls F top n modes idmap (fun _ _ h => h).
  Definition pinned_cube_boundary := wall_region F pinned_cube_facets pinned_cube_region.

  Definition pinned_cube_rectangles :
    iterated_facet_intersections F pinned_cube_facets pinned_cube_region solid.
  Proof.
    refine (pattern_rectangles F top n solid modes idmap (fun _ _ h => h)
      (fun _ => Unit) pinned_cube_region _ _).
    - intro p. split; [intro h; exact (tt,h)|intro h; exact (snd h)].
    - intros b r valid h. apply (matched_box_solid n bound X b r valid).
      intro p. split.
      + intro v. exact (snd (fst (h p) v)).
      + intro v. exact (snd (h p) (tt,v)).
  Defined.

  Definition pinned_cube_arrow_chart :
    (cube_suspension (pattern_dimension n modes) -> X) <~>
      (wall_sphere pinned_cube_facets -> X) :=
    equiv_path _ _ (ap (fun A : Type0 => A -> X)
      (pattern_sphere F top n modes idmap (fun _ _ h => h))^).

  Definition pinned_cube_chart :
    (cube_suspension (pattern_dimension n modes) -> X) <~>
      region_sections17 proper F weak k X pinned_cube_boundary :=
    first_wall_equiv proper F weak k (face_reflexive n) X
      pinned_cube_facets pinned_cube_region pinned_cube_rectangles oE pinned_cube_arrow_chart.

  Definition pinned_cube_chart_constant (x : X) :
    pinned_cube_chart (fun _ => x) =
      const17 proper F weak k (region_member pinned_cube_boundary) x.
  Proof.
    refine (ap (first_wall_equiv proper F weak k (face_reflexive n) X
      pinned_cube_facets pinned_cube_region pinned_cube_rectangles)
      (arrow_transport_constant _ x) @ _).
    apply first_wall_constant.
  Defined.
End Sphere.

Section Product.
  Context `{Funext} (n m top : nat) (lmode : GridAxisPattern n) (rmode : GridAxisPattern m)
    (bound : (n+m < 17)%nat) (X : Type0).
  Local Notation F := (@face (n+m)).
  Local Notation proper := (@proper_face (n+m)).
  Local Notation weak := (grid_weaken (n+m)).
  Local Notation k := (cell_dim (n+m)).
  Local Notation solid := (solid_room proper F weak k X).
  Local Notation l := (first_block n m).
  Local Notation r := (second_block n m).
  Definition pinned_left_facets := pattern_walls F top n lmode l (first_block_face n m).
  Definition pinned_right_facets := pattern_walls F top m rmode r (second_block_face n m).
  Definition pinned_product_region := grid_box_region (n+m)
    (join_blocks n m (pattern_box top n lmode) (pattern_box top m rmode)).
  Definition pinned_product_boundary := wall_region F pinned_right_facets
    (wall_region F pinned_left_facets pinned_product_region).
  Local Notation ready b := (solid_clips proper F weak k X pinned_left_facets b).

  Definition pinned_product_rectangles :
    iterated_facet_intersections F pinned_right_facets pinned_product_region (fun b => ready b).
  Proof.
    refine (pattern_rectangles F top m (fun b => ready b) rmode r (second_block_face n m)
      (fun p => in_box n (l p) (pattern_box top n lmode)) pinned_product_region _ _).
    - intro p. exact (join_blocks_membership n m p (pattern_box top n lmode) (pattern_box top m rmode)).
    - intros b rb hr hb.
      refine (pattern_rectangles F top n solid lmode l (first_block_face n m)
        (fun p => in_box m (r p) rb) b _ _).
      + intro p. split.
        * intro h. exact (snd (fst (hb p) h),fst (fst (hb p) h)).
        * intros [a c]. exact (snd (hb p) (c,a)).
      + intros c lb hl hc.
        refine (matched_box_solid (n+m) bound X c (join_blocks n m lb rb)
          (join_blocks_valid n m lb rb hl hr) _).
        intro p. split.
        * intro h. destruct (fst (hc p) h) as [right left].
          exact (snd (join_blocks_membership n m p lb rb) (left,right)).
        * intro h. destruct (fst (join_blocks_membership n m p lb rb) h) as [left right].
          exact (snd (hc p) (right,left)).
  Defined.

  Local Definition prepared : ready pinned_product_region :=
    iterated_intersections_base F pinned_right_facets pinned_product_region (fun b => ready b)
      pinned_product_rectangles.
  Local Definition first := first_wall_equiv proper F weak k (face_reflexive (n+m)) X
    pinned_left_facets pinned_product_region prepared.
  Local Definition second := second_wall_chart proper F weak k (face_reflexive (n+m)) X
    pinned_left_facets pinned_product_region prepared first pinned_right_facets pinned_product_rectangles.

  Definition pinned_product_arrow_chart :
    (cube_suspension (pattern_dimension n lmode) * cube_suspension (pattern_dimension m rmode) -> X)
      <~> (wall_sphere pinned_right_facets -> wall_sphere pinned_left_facets -> X).
  Proof.
    refine (equiv_path _ _ (ap011 (fun L R : Type0 => R -> L -> X)
      (pattern_sphere F top n lmode l (first_block_face n m))^
      (pattern_sphere F top m rmode r (second_block_face n m))^) oE _).
    refine (equiv_adjointify (fun f y x => f (x,y)) (fun g p => g (snd p) (fst p)) _ _).
    - intro g. reflexivity.
    - intro f. apply path_forall. intros [x y]. reflexivity.
  Defined.

  Definition pinned_product_chart := second.1 oE pinned_product_arrow_chart.
  Definition pinned_product_chart_constant (x : X) :
    pinned_product_chart (fun _ => x) =
      const17 proper F weak k (region_member pinned_product_boundary) x.
  Proof.
    refine (ap second.1 (two_arrow_transport_constant _ _ x) @ _).
    refine (second.2 (fun _ => x) @ _).
    exact (ap (restrict_region_sections17 proper F weak k X
      (fun p (h : region_member pinned_product_boundary p) => fst h))
      (first_wall_constant proper F weak k (face_reflexive (n+m)) X
        pinned_left_facets pinned_product_region prepared x)).
  Defined.
End Product.

