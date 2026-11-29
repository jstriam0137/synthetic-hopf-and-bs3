From HoTT Require Import Basics Types Truncations.
Require Import PolarAssembly UniversalAxis.
Require SimpleConnectivityAtChart MarkedPoleCover.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagwiseChartInput.
Module S:=SimpleConnectivityAtChart.SimpleConnectivityAtChart.
Module O:=S.O.
Module W:=O.W.
Module M:=O.M.
Module R:=O.R.
Module K:=MarkedPoleCover.MarkedPoleCover.
Local Notation corrected:=OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal.
Local Opaque O.axial corrected R.rotation_group R.axes M.diagonals W.sphere W.reflection
  polar_frame_plane chart_on_frames.
Section Charts.
Context `{Univalence}.

Local Ltac sync_heads x y:=
 lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>sync_heads f g;sync_heads a b | _=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end.

(** State the two restrictions directly in the language of polar charts. *)
Definition from_charts
 (h:forall T (i:R.axes T)(d:M.diagonals T)(w:W.frames_at T),
    chart_to_plane(O.axial T i) w=chart_to_plane(corrected T d) w):S.agreement.
Proof.
 intros [[T w] [i d]].
 first [timeout 8 exact (h T i d w) |
  let term:=constr:(h T i d w) in let ty:=type of term in
  let x:=eval cbv beta iota zeta delta [chart_to_plane] in ty in
  lazymatch goal with |- ?G=>
   let y:=eval cbv beta iota zeta delta [ConcretePolarConnectivity.ConcretePolarConnectivity.axial
    K.marked S.P.marking_to_plane chart_to_plane M.flag_axis M.flag_diagonal
    proj1 proj2 fst snd] in G in sync_heads x y; exact term end].
Defined.
End Charts.
End FlagwiseChartInput.
