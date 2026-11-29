(** A uniform mapping-space chart for the subdivided boundary of an
    n-cube. The one-axis case is S^0 and needs no connectedness. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions
  Geometry.GridRectangles Geometry.WallUnions Geometry.WallModel Geometry.DoubleWallModel.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Fixpoint cube_suspension (n : nat) : Type0 :=
  match n with O => Empty | S k => Susp (cube_suspension k) end.

Definition cube_suspension_sphere (n : nat) : cube_suspension (S n) = Sphere n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (Susp (cube_suspension (S n)) = Susp (Sphere n)).
  exact (ap Susp IH).
Defined.

Section CoordinateSphere.
  Context {C : Type0} (F : C -> C -> Type0) (top : nat).
  Definition coordinate_wall_sphere (n : nat) : forall (a : C -> grid_cell n)
    (f : respects F n a), wall_sphere (coordinate_walls F top n a f) = cube_suspension n.
  Proof.
    induction n as [|n IH]; intros a f; [reflexivity|].
    cbn [coordinate_walls wall_sphere cube_suspension].
    exact (ap Susp (IH (fun p => snd (a p)) (fun p q h => snd (f p q h)))).
  Defined.
End CoordinateSphere.

Section Cubes.
  Context `{Funext} (n top : nat) (bound : n < 17) (X : Type0).
  Local Notation F := (@face n).
  Local Notation proper := (@proper_face n).
  Local Notation weak := (grid_weaken n).
  Local Notation k := (cell_dim n).
  Definition cube_region := grid_box_region n (cube_box top n).
  Definition cube_facets := coordinate_walls F top n idmap (fun _ _ h => h).
  Definition cube_boundary := wall_region F cube_facets cube_region.
  Local Notation solid := (solid_room proper F weak k X).

  Definition cube_rectangles : iterated_facet_intersections F cube_facets cube_region solid.
  Proof.
    refine (cubical_rectangles F top n solid idmap (fun _ _ h => h)
      (fun _ => Unit) cube_region _ _).
    - intro p. split; [intro h; exact (tt,h)|intro h; exact (snd h)].
    - intros b r valid h. apply (matched_box_solid n bound X b r valid).
      intro p. split.
      + intro v. exact (snd (fst (h p) v)).
      + intro v. exact (snd (h p) (tt,v)).
  Defined.

  Definition cube_arrow_chart :
    (cube_suspension n -> X) <~> (wall_sphere cube_facets -> X).
  Proof.
    exact (equiv_path _ _ (ap (fun T : Type0 => T -> X)
      (coordinate_wall_sphere F top n idmap (fun _ _ h => h))^)).
  Defined.

  Definition cube_chart : (cube_suspension n -> X) <~>
    region_sections17 proper F weak k X cube_boundary :=
    first_wall_equiv proper F weak k (face_reflexive n) X
      cube_facets cube_region cube_rectangles oE cube_arrow_chart.
End Cubes.

Definition sphere_grid_chart `{Funext} (n top : nat) (bound : S n < 17) (X : Type0) :
  (Sphere n -> X) <~> region_sections17 (@proper_face (S n)) (@face (S n))
    (grid_weaken (S n)) (cell_dim (S n)) X (cube_boundary (S n) top) :=
  cube_chart (S n) top bound X oE
    equiv_path _ _ (ap (fun T : Type0 => T -> X) (cube_suspension_sphere n)^).

