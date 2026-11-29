From HoTT Require Import Basics Types HSet Pointed Truncations Colimits.Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import TorsorCoordinates ProjectivePlane WindingPushout.
Require MarkedSpanConnectivity GroupoidFiberTotal TransportedOrbitClasses SmallPolarModels PolarOrbitInput MarkedBaseConnectivity SmallLowerAssembly.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RestrictedOrbitClasses.
Import PolarOrbitInput.PolarOrbitInput.
Import SmallPolarModels.SmallPolarModels.
Local Notation flag_connected:=MarkedBaseConnectivity.MarkedBaseConnectivity.flag_base_connected.
Local Notation axis_connected:=MarkedBaseConnectivity.MarkedBaseConnectivity.axis_base_connected.
Local Notation diagonal_connected:=MarkedBaseConnectivity.MarkedBaseConnectivity.diagonal_base_connected.
Local Opaque R.rotation_group R.axes M.diagonals PolarOrbitInput.PolarOrbitInput.S.W.frames_at PolarOrbitInput.PolarOrbitInput.S.W.sphere PolarOrbitInput.PolarOrbitInput.S.W.reflection.
Local Opaque LowerOrbitTests.LowerOrbitTests.group_coordinates.
Definition use_chart `{Univalence}{J U V L X:Type}{u:J->U}{v:J->V}{l:Pushout u v->L}{r:Pushout u v->X}{C:Type}
 (charts:merely C)(calc:C->forall A:AbGroup@{Set},SecondOrbitExactness.SecondOrbitExactness.exact_at u v l r (SmallLowerAssembly.SmallLowerAssembly.coeff A 3)):
 forall A:AbGroup@{Set},SecondOrbitExactness.SecondOrbitExactness.exact_at u v l r (SmallLowerAssembly.SmallLowerAssembly.coeff A 3):=
 fun A=>Trunc_rec (fun d=>calc d A) charts.
Local Opaque SecondOrbitExactness.SecondOrbitExactness.exact_at.
Definition chart_inputs `{Univalence}{J U V X:Type}{u:J->U}{v:J->V}{j:J}
 {l:Pushout u v->real_projective_plane}{r:Pushout u v->X}
 (_:merely(LowerOrbitTests.LowerOrbitTests.group_coordinates u v j l r)):=
 TransportedOrbitClasses.TransportedOrbitClasses.from_chart u v j l r.
(** Compute the class from the original marked chart. The transfer to the
    small model and the proof of exactness use the same representative. *)
Local Definition exact_from_coordinates `{Univalence} {J U V X : Type}
  {u : J -> U} {v : J -> V} {j : J}
  {l : Pushout u v -> real_projective_plane} {r : Pushout u v -> X}
  (coordinates : merely (LowerOrbitTests.LowerOrbitTests.group_coordinates u v j l r))
  (sj : IsSmall@{Set _} J) (su : IsSmall@{Set _} U) (sv : IsSmall@{Set _} V)
  (sl : IsSmall@{Set _} real_projective_plane) (sx : IsSmall@{Set _} X)
  (cj : IsConnected (Tr 0) J) (cu : IsConnected (Tr 0) U) (cv : IsConnected (Tr 0) V)
  (cl : IsConnected (Tr 0) real_projective_plane) (cx : IsConnected (Tr 0) X)
  (tj : IsTrunc 1 (Tr 2 J)) (tu : IsTrunc 1 (Tr 2 U))
  (tv : IsTrunc 1 (Tr 2 V)) (tx : IsTrunc 1 (Tr 2 X)) :=
  use_chart coordinates
    (TransportedOrbitClasses.TransportedOrbitClasses.from_large
      u v j l r sj su sv sl sx cj cu cv cl cx tj tu tv tx).
Section Geometry.
Context `{Univalence}.
Let F:=AxialChartSquare.AxialChartSquare.frame_family.
Local Definition one (N:R.base->Type)(is_set:forall t,IsHSet(N t)):=
 GroupoidFiberTotal.GroupoidFiberTotal.marked_one F (torsors_one_type R.rotation_group)
  PolarOrbitInput.PolarOrbitInput.one_fiber N is_set.
Local Definition one_flag:=one (fun t=>(R.axes t*M.diagonals t)%type)
 (fun t=>@istrunc_prod _ 0 (M.axes_set t) _ (M.diagonals_set t)).
Local Definition one_axis:=one R.axes M.axes_set.
Local Definition one_diagonal:=one M.diagonals M.diagonals_set.
Local Definition one_total:=GroupoidFiberTotal.GroupoidFiberTotal.total_one F
 (torsors_one_type R.rotation_group) PolarOrbitInput.PolarOrbitInput.one_fiber.
Local Opaque flags_small axis_small diagonal_small plane_small frames_small PolarOrbitInput.PolarOrbitInput.frame PolarOrbitInput.PolarOrbitInput.S.projection.
Context (a:PolarOrbitInput.PolarOrbitInput.S.agreement).
Let coordinates:=PolarOrbitInput.PolarOrbitInput.chart a.
Definition second :=
  MarkedSpanConnectivity.MarkedSpanConnectivity.close F R.axes M.diagonals
    (exact_from_coordinates coordinates flags_small axis_small diagonal_small plane_small frames_small)
    PolarOrbitInput.PolarOrbitInput.fiber_connected flag_connected axis_connected diagonal_connected
    winding_plane_connected (torsors_connected R.rotation_group) one_flag one_axis one_diagonal one_total.
End Geometry.
End RestrictedOrbitClasses.
