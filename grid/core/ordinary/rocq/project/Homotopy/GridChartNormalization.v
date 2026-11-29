(** Constant-map computation for the shared ordinary sphere/product
    charts, including the disconnected zero-dimensional sphere. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions Geometry.GridRectangles Geometry.GridBlocks
  Geometry.GridSphereCharts Geometry.GridProductCharts Geometry.WallUnions Geometry.WallModel
  Geometry.DoubleWallModel Carriers.CarrierCharts Cochains.SectionHeight.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition arrow_transport_constant {A B X : Type0} (p : A = B) (x : X)
  : equiv_path _ _ (ap (fun T : Type0 => T -> X) p) (fun _ => x) = (fun _ => x).
Proof. destruct p. reflexivity. Defined.

Definition two_arrow_transport_constant {A B C D X : Type0}
  (p : A = B) (q : C = D) (x : X)
  : equiv_path _ _ (ap011 (fun L R : Type0 => R -> L -> X) p q)
      (fun _ _ => x) = (fun _ _ => x).
Proof. destruct p, q. reflexivity. Defined.

Section Sphere.
  Context `{Funext} (n top : nat) (bound : n < 17) (X : Type0).
  Local Notation F := (@face n).
  Local Notation proper := (@proper_face n).
  Local Notation weak := (grid_weaken n).
  Local Notation k := (cell_dim n).
  Definition cube_chart_constant (x : X) :
    cube_chart n top bound X (fun _ => x) =
      const17 proper F weak k (region_member (cube_boundary n top)) x.
  Proof.
    unfold cube_chart.
    refine (ap (first_wall_equiv proper F weak k (face_reflexive n) X
      (cube_facets n top) (cube_region n top)
      (cube_rectangles n top bound X))
      (arrow_transport_constant _ x) @ _).
    apply first_wall_constant.
  Defined.
End Sphere.

Definition sphere_chart_constant `{Funext} n top (bound : S n < 17)
  (X : Type0) (x : X) : sphere_grid_chart n top bound X (fun _ => x) =
    const17 (@proper_face (S n)) (@face (S n)) (grid_weaken (S n))
      (cell_dim (S n)) (region_member (cube_boundary (S n) top)) x.
Proof.
  exact (ap (cube_chart (S n) top bound X) (arrow_transport_constant _ x)
    @ cube_chart_constant (S n) top bound X x).
Defined.

Section Product.
  Context `{Funext} (n m top : nat) (bound : n+m < 17) (X : Type0).
  Local Notation F := (@face (n+m)).
  Local Notation proper := (@proper_face (n+m)).
  Local Notation weak := (grid_weaken (n+m)).
  Local Notation k := (cell_dim (n+m)).
  Local Notation left := (product_left_facets n m top).
  Local Notation right := (product_right_facets n m top).
  Local Notation base := (product_cube_region n m top).
  Local Definition prepared := iterated_intersections_base F right base
    (fun b => solid_clips proper F weak k X left b)
    (product_rectangles n m top bound X).
  Local Definition first := first_wall_equiv proper F weak k
    (face_reflexive (n+m)) X left base prepared.
  Local Definition second := second_wall_chart proper F weak k
    (face_reflexive (n+m)) X left base prepared first right
    (product_rectangles n m top bound X).

  Definition cube_product_constant (x : X) :
    cube_product_chart n m top bound X (fun _ => x) =
      const17 proper F weak k (region_member (product_boundary_region n m top)) x.
  Proof.
    refine (ap second.1 (two_arrow_transport_constant _ _ x) @ _).
    refine (second.2 (fun _ => x) @ _).
    exact (ap (restrict_region_sections17 proper F weak k X
      (fun p (h : region_member (product_boundary_region n m top) p) => fst h))
      (first_wall_constant proper F weak k (face_reflexive (n+m)) X
        left base prepared x)).
  Defined.
End Product.

Definition product_arrow_transport_constant {A B C D X : Type0}
  (p : A = B) (q : C = D) (x : X)
  : equiv_path _ _ (ap011 (fun L R : Type0 => L * R -> X) p q)
      (fun _ => x) = (fun _ => x).
Proof. destruct p, q. reflexivity. Defined.

Definition sphere_product_constant `{Funext} n m top
  (bound : (S n)+(S m) < 17) (X : Type0) (x : X) :
  sphere_product_chart n m top bound X (fun _ => x) =
    const17 (@proper_face ((S n)+(S m))) (@face ((S n)+(S m)))
      (grid_weaken ((S n)+(S m))) (cell_dim ((S n)+(S m)))
      (region_member (product_boundary_region (S n) (S m) top)) x.
Proof.
  exact (ap (cube_product_chart (S n) (S m) top bound X)
      (product_arrow_transport_constant _ _ x)
    @ cube_product_constant (S n) (S m) top bound X x).
Defined.

Definition sphere_carrier_constant `{Funext} n top (bound : n < 10)
  (X : Type0) (x : X) : sphere_carrier_chart n top bound X (fun _ => x) =
    const10 (@proper_face (S n)) (@face (S n)) (grid_weaken (S n))
      (cell_dim (S n)) (region_member (cube_boundary (S n) top)) x.
Proof.
  exact (ap (fun s => s.1.1.1.1.1.1.1)
    (sphere_chart_constant n top (sphere_backend_bound n bound) X x)).
Defined.

Definition product_carrier_constant `{Funext} n m top (bound : n+m < 15)
  (X : Type0) (x : X) : product_carrier_chart n m top bound X (fun _ => x) =
    const15 (@proper_face ((S n)+(S m))) (@face ((S n)+(S m)))
      (grid_weaken ((S n)+(S m))) (cell_dim ((S n)+(S m)))
      (region_member (product_boundary_region (S n) (S m) top)) x.
Proof.
  exact (ap (fun s => s.1.1)
    (sphere_product_constant n m top (product_backend_bound n m bound) X x)).
Defined.

