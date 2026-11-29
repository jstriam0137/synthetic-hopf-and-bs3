(** The coordinate changes of the existing product chart evaluate its
    right outer pole at the actual south pole of the library sphere. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks Geometry.GridSphereCharts
  Geometry.GridRectangles Geometry.WallModel Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.PinnedCarrierCharts Geometry.ActiveGrid.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Local Definition cast {A B : Type0} (p : A = B) := equiv_path _ _ p.

Definition cast_susp_south {A B : Type0} (p : A = B) :
  cast (ap Susp p) South = South.
Proof. destruct p. reflexivity. Defined.

Definition cast_cube_south d : cast (cube_suspension_sphere d) South = South.
Proof. destruct d as [|d]; [reflexivity|exact (cast_susp_south (cube_suspension_sphere d))]. Defined.

Local Definition cast_comp {A B C : Type0} (p : A = B) (q : B = C) (a : A) :
  cast (p @ q) a = cast q (cast p a).
Proof. destruct p, q. reflexivity. Defined.

Definition cast_count_south k d (p : S k = S d) :
  cast (ap cube_suspension p) South = South.
Proof.
  assert (q : k = d) by exact (ap (fun n => match n with O => 0 | S r => r end) p).
  destruct q. rewrite (@path_ishprop _ _ p idpath). reflexivity.
Defined.

Local Definition index_south k d (p : S k = S d) :
  cast (ap cube_suspension p @ cube_suspension_sphere d) South = South :=
  cast_comp _ _ South @ ap (cast (cube_suspension_sphere d)) (cast_count_south k d p)
    @ cast_cube_south d.

Local Definition precompose_pair {A B C D X : Type0} (p : A = B) (q : C = D)
  (g : B * D -> X) (a : A) (c : C) :
  equiv_path _ _ (ap011 (fun L R : Type0 => L * R -> X) p^ q^) g (a,c)
    = g (cast p a, cast q c).
Proof. destruct p, q. reflexivity. Defined.

Local Definition precompose_curried {A B C D X : Type0} (p : A = B) (q : C = D)
  (g : D -> B -> X) (a : A) (c : C) :
  equiv_path _ _ (ap011 (fun L R : Type0 => R -> L -> X) p^ q^) g c a
    = g (cast q c) (cast p a).
Proof. destruct p, q. reflexivity. Defined.

Section Changes.
  Context `{Funext} (d : nat) (bound : d <= 7) (X : Type0).
  Local Notation m := (active_input_pattern d).
  Local Notation idim := (active_input_dimension d bound).
  Local Notation left := (pinned_left_facets 8 8 127 m).
  Local Notation right := (pinned_right_facets 8 8 127 m).
  Local Notation pi := (pattern_sphere_index 8 m d idim).
  Local Notation pl := (pattern_sphere (@face 16) 127 8 m (first_block 8 8) (first_block_face 8 8)).
  Local Notation pr := (pattern_sphere (@face 16) 127 8 m (second_block 8 8) (second_block_face 8 8)).
  Definition active_pair_coordinates (g : Sphere d * Sphere d -> X) :
    wall_sphere right -> wall_sphere left -> X :=
    pinned_product_arrow_chart 8 8 127 m m X
      (equiv_path _ _ (ap011 (fun L R : Type0 => L * R -> X) pi^ pi^) g).
  Definition active_left_coordinate (x : wall_sphere left) : Sphere d := cast pi (cast pl x).
  Definition active_right_coordinate (y : wall_sphere right) : Sphere d := cast pi (cast pr y).
  Definition active_pair_coordinates_beta g x y :
    active_pair_coordinates g y x = g (active_left_coordinate x,active_right_coordinate y) :=
    precompose_curried pl pr _ x y @ precompose_pair pi pi g (cast pl x) (cast pr y).
  Definition active_left_coordinate_south : active_left_coordinate South = South.
  Proof. exact (ap (cast pi) (cast_susp_south _) @ index_south _ _ idim). Defined.
  Definition active_right_coordinate_south : active_right_coordinate South = South.
  Proof. exact (ap (cast pi) (cast_susp_south _) @ index_south _ _ idim). Defined.

  Definition active_right_pole_coordinates g : active_pair_coordinates g South =
    (fun x => g (active_left_coordinate x,South)).
  Proof.
    apply path_forall. intro x. exact (active_pair_coordinates_beta g x South
      @ ap (fun y => g (active_left_coordinate x,y)) active_right_coordinate_south).
  Defined.
  Definition active_left_pole_coordinates g : (fun y => active_pair_coordinates g y South) =
    (fun y => g (South,active_right_coordinate y)).
  Proof.
    apply path_forall. intro y. exact (active_pair_coordinates_beta g South y
      @ ap (fun x => g (x,active_right_coordinate y)) active_left_coordinate_south).
  Defined.
End Changes.


