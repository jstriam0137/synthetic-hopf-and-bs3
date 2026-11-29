From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
Require PolarOrbitFrames AxialFrameCoordinates LowerOrbitTests.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module PolarOrbitInput.
Include PolarOrbitFrames.PolarOrbitFrames.
Local Notation corrected:=OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal.
Local Opaque S.O.axial corrected S.W.frames_at S.W.sphere S.W.reflection R.rotation_group.
Section Chart.
Context `{Univalence}(a:S.agreement).
Local Definition marked_chart:=AxialFrameCoordinates.AxialFrameCoordinates.from_frames
  (S.P.marking_to_plane M.diagonals corrected) a frame.

(** Keep the source, target, base flag and the two flag projections at
    the common universe instance of this diagram. *)
Local Ltac diagram_inputs k :=
 let t:=type of marked_chart in let t':=eval cbv beta zeta in t in lazymatch t' with
 | ?carrier (?m (@LowerOrbitTests.LowerOrbitTests.group_coordinates ?J ?U ?V ?L ?X ?u ?v ?j ?l ?r)) =>
   k J U V L X u v j l r
 end.
Definition flags:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>exact J)).
Definition flag:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>exact j)).
Definition u:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>exact u)).
Definition v:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>exact v)).
Definition r:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>exact r)).
Definition base:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>exact (@pushl J U V u v (u j)))).

(** The left map here is the same corrected projection used by the
    independently checked simply connected pushout. *)
Definition chart:=ltac:(diagram_inputs ltac:(fun J U V L X u v j l r=>
 let p:=constr:(@LowerOrbitTests.LowerOrbitTests.group_coordinates J U V L X u v j (S.projection a) r) in
 exact (marked_chart : merely p))).
End Chart.
End PolarOrbitInput.
