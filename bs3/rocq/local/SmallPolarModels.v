From HoTT Require Import Basics Types HSet Pointed Truncations Colimits.Pushout.
Require Import ProjectivePlane.
Require AxialChartSquare SmallOrbitPushout.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module SmallPolarModels.

Module S:=SmallOrbitPushout.SmallOrbitPushout.

Module R:=S.R.
Module M:=S.M.
Local Opaque R.rotation_group R.axes M.diagonals S.W.frames_at S.W.sphere S.W.reflection.
Section Models.
Context `{Univalence}.
Let F:=AxialChartSquare.AxialChartSquare.frame_family.
Let T:=sig F.
Let A:=fun w:T=>R.axes w.1.
Let D:=fun w:T=>M.diagonals w.1.
Definition frames_small:IsSmall@{Set _} T:=S.frames.
Definition flags_small:IsSmall@{Set _} {w:T & (A w*D w)%type}:=
  S.sigma_closed_issmall (fun w:T=>(A w*D w)%type) frames_small (fun _=>S.issmall_in _).
Definition axis_small:IsSmall@{Set _} (sig A):=
  S.sigma_closed_issmall A frames_small (fun _=>S.issmall_in _).
Definition diagonal_small:IsSmall@{Set _} (sig D):=
  S.sigma_closed_issmall D frames_small (fun _=>S.issmall_in _).
Definition plane_small:IsSmall@{Set _} real_projective_plane:=S.plane.
End Models.
End SmallPolarModels.
