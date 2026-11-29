From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import Join HomotopyGroup.
From HoTT.Spaces Require Import Circle.
From HoTT.Algebra.Groups Require Import Group.
Require Import SpinAxis ProjectivePlane PlaneCofiber UniversalAxis PolarAssembly PolygonPolarChart SignedChartAtNormal PoleFrameLoops.
Require OrientedSquareOrbit SquarePolarAssembly SquareTour.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

(** At a chosen signed pole of a polar chart its entire direction space
    is the polar circle. The pointed two-element set may vary. *)
Definition direction_at_signed_pole `{Univalence} (T:two_point_sets)(s:T.1)(k:polar_coeff T) :
  axis_direction (polar_antipode (T;k)) (joinl s) <~> polar_circle (T;k).
Proof.
  pose (D:=fun t:sig PlaneCofiber.U=> forall q:polar_coeff t.1,
    axis_direction (polar_antipode (t.1;q)) (joinl t.2) <~> polar_circle (t.1;q)).
  exact (transport D (@path_contr _ PlaneCofiber.marked_contr (two_point_origin;true) (T;s))
    UniversalAxis.polar_left_fiber k).
Defined.

Module AxialCircleGenerator.
Module O:=OrientedSquareOrbit.OrientedSquareOrbit.
Module Tour:=SquareTour.SquareTour.
Module S:=SquarePolarAssembly.SquarePolarAssembly.
Module W:=S.W.
Section Rotation.
Context `{Univalence}.
Local Definition chart (m:O.marks):=S.coordinate_polar_chart m.1 (O.axial m) (Tour.square_tour m.1 (O.axial m)).
Local Definition label (m:O.marks):(chart m).1.1.1:=O.sign m.
Local Definition equator (m:O.marks):S.S.graph m.1 (O.axial m) <~> polar_circle (chart m).1.
Proof.
  refine (_ oE S.sub m.1 (O.axial m)).
  let c:=eval cbv beta zeta iota delta [chart S.coordinate_polar_chart] in (chart m) in
  lazymatch c with
  | @signed_tour_chart ?U ?z ?C ?V ?a ?r ?f ?h ?arc ?tour =>
    exact (@signed_chart_equator U z C V a r f h arc tour)
  end.
Defined.
Local Definition sph (m:O.marks):=polar_sphere (chart m).1.
Local Definition pole (m:O.marks):sph m:=joinl (label m).
Local Definition directions (m:O.marks):sph m->Type:=axis_direction (polar_antipode (chart m).1).
Local Definition graph_at_pole (m:O.marks):S.S.graph m.1 (O.axial m) <~> directions m (pole m) :=
  (direction_at_signed_pole (chart m).1.1 (label m) (chart m).1.2)^-1 oE equator m.
Local Definition simple (m:O.marks):IsConnected (Tr 1) (sph m):=
  @isconnected_equiv' (Tr 1) _ _ (chart m).2.1 (W.sphere_connected m.1).
Local Definition raw:={m:O.marks & W.frames_at m.1}.
Local Definition from_polar:{m:O.marks & sig (directions m)} <~> raw :=
  equiv_functor_sigma_id (fun m:O.marks=>(chart_on_frames (chart m))^-1%equiv).
Definition map_from_circle:Circle->raw :=
  from_polar o include_pole_frames sph pole directions o
  (equiv_functor_sigma_id graph_at_pole oE O.square_total^-1).
Definition map_connected:IsConnMap (Tr 0) map_from_circle.
Proof.
  unfold map_from_circle. apply conn_map_compose.
  - apply conn_map_compose.
    + intro t. apply isconnected_contr. exact _.
    + exact (pole_inclusion_connected sph pole directions simple).
  - intro t. apply isconnected_contr. exact _.
Defined.
Definition generates (z:Circle):forall g, merely (hfiber (WindingPushout.group_action_on_paths map_from_circle z) g).
Proof.
  simple refine (Trunc_ind _ _). intro p. pose (s:=@isconnmap_ap_isconnmap _ (-1) _ _ map_from_circle map_connected z z).
  refine (Trunc_functor (-1) _ (@center _ (s p))). intros [q h]. exact (tr q;ap tr h).
Defined.
End Rotation.
End AxialCircleGenerator.
