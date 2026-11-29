(** One two-block wall calculation for products of all sphere boundaries.
    Rectangle preparation is inductive in each block, not cellwise. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions
  Geometry.GridRectangles Geometry.GridBlocks Geometry.GridSphereCharts
  Geometry.WallUnions Geometry.WallModel Geometry.DoubleWallModel.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Products.
  Context `{Funext} (n m top : nat) (bound : n+m < 17) (X : Type0).
  Local Notation F := (@face (n+m)).
  Local Notation proper := (@proper_face (n+m)).
  Local Notation weak := (grid_weaken (n+m)).
  Local Notation k := (cell_dim (n+m)).
  Local Notation solid := (solid_room proper F weak k X).
  Local Notation l := (first_block n m).
  Local Notation r := (second_block n m).
  Definition product_left_facets := coordinate_walls F top n l (first_block_face n m).
  Definition product_right_facets := coordinate_walls F top m r (second_block_face n m).
  Definition product_cube_region := grid_box_region (n+m)
    (join_blocks n m (cube_box top n) (cube_box top m)).
  Definition product_boundary_region := wall_region F product_right_facets
    (wall_region F product_left_facets product_cube_region).
  Local Notation ready b := (solid_clips proper F weak k X product_left_facets b).

  Definition product_rectangles :
    iterated_facet_intersections F product_right_facets product_cube_region (fun b => ready b).
  Proof.
    refine (cubical_rectangles F top m (fun b => ready b) r (second_block_face n m)
      (fun p => in_box n (l p) (cube_box top n)) product_cube_region _ _).
    - intro p. exact (join_blocks_membership n m p (cube_box top n) (cube_box top m)).
    - intros b rb hr hb.
      refine (cubical_rectangles F top n solid l (first_block_face n m)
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

  Local Definition prepared : ready product_cube_region :=
    iterated_intersections_base F product_right_facets product_cube_region (fun b => ready b)
      product_rectangles.

  Definition product_arrow_chart :
    (cube_suspension n * cube_suspension m -> X) <~>
      (wall_sphere product_right_facets -> wall_sphere product_left_facets -> X).
  Proof.
    refine (equiv_path _ _ (ap011 (fun L R : Type0 => R -> L -> X)
      (coordinate_wall_sphere F top n l (first_block_face n m))^
      (coordinate_wall_sphere F top m r (second_block_face n m))^) oE _).
    refine (equiv_adjointify (fun f y x => f (x,y)) (fun g p => g (snd p) (fst p)) _ _).
    - intro g. reflexivity.
    - intro f. apply path_forall. intros [x y]. reflexivity.
  Defined.

  Definition cube_product_chart :
    (cube_suspension n * cube_suspension m -> X) <~>
      region_sections17 proper F weak k X product_boundary_region :=
    (second_wall_chart proper F weak k (face_reflexive (n+m)) X
      product_left_facets product_cube_region prepared
      (first_wall_equiv proper F weak k (face_reflexive (n+m)) X
        product_left_facets product_cube_region prepared)
      product_right_facets product_rectangles).1 oE product_arrow_chart.
End Products.

Definition sphere_product_chart `{Funext} (n m top : nat)
  (bound : (S n)+(S m) < 17) (X : Type0) :
  (Sphere n * Sphere m -> X) <~>
    region_sections17 (@proper_face ((S n)+(S m))) (@face ((S n)+(S m)))
      (grid_weaken ((S n)+(S m))) (cell_dim ((S n)+(S m))) X
      (product_boundary_region (S n) (S m) top) :=
  cube_product_chart (S n) (S m) top bound X oE
    equiv_path _ _ (ap011 (fun L R : Type0 => L * R -> X)
      (cube_suspension_sphere n)^ (cube_suspension_sphere m)^).

