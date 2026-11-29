From HoTT Require Import Basics Types HSet Pointed Truncations Colimits.Pushout.
Require SmallPolarModels SmallOrbitDiagram PolarOrbitInput.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module SmallPolarOrbit.
Module P:=PolarOrbitInput.PolarOrbitInput.
Module Q:=SmallPolarModels.SmallPolarModels.
Module G:=SmallOrbitDiagram.SmallOrbitDiagram.

Section Diagram.
Context `{Funext} {J U V L T:Type} (u:J->U)(v:J->V)(j:J)
  (l:Pushout u v->L)(r:Pushout u v->T)(c:merely (G.K.group_coordinates u v j l r)).
Context (sj:IsSmall@{Set _} J)(su:IsSmall@{Set _} U)(sv:IsSmall@{Set _} V)
  (sl:IsSmall@{Set _} L)(st:IsSmall@{Set _} T).
Definition transport_chart:=Trunc_functor (-1) (G.transfer u v j l r sj su sv sl st) c.
End Diagram.

Local Opaque G.K.group_coordinates AxialChartSquare.AxialChartSquare.frame_family
  Q.R.rotation_group Q.R.axes Q.M.diagonals P.frame P.S.projection.
Local Opaque Q.flags_small Q.axis_small Q.diagonal_small Q.plane_small Q.frames_small.

(** The marked basepoints of the five small pointed types are the inverse
    images of the actual basepoints. The three fundamental-group squares
    identify the diagonal inclusion, the axial sign and the forgetful map. *)
Definition charts `{Univalence}(a:P.S.agreement):=
  @transport_chart _ _ _ _ _ _ _ _ _ _ _ (P.chart a)
    Q.flags_small Q.axis_small Q.diagonal_small Q.plane_small Q.frames_small.
End SmallPolarOrbit.
