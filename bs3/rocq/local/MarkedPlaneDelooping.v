From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane UniversalAxis PolarAssembly.
Require Import TorsorCoordinates.
Require MarkedPoleCover PlaneLegTruncation.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module MarkedPlaneDelooping.
Module W:=OctahedralFrames.OctahedralFrames.
Module M:=W.M.
Module K:=MarkedPoleCover.MarkedPoleCover.
Local Opaque W.sphere W.frames_at W.reflection W.R.rotation_group W.R.axes M.diagonals.
Section PolarSpan.
Context `{Univalence} (ax:forall T,W.R.axes T->polar_chart (W.sphere T)(W.reflection T)).
Let f:=polar_frame_plane o K.marked ax.
Context (g:W.diagonal_frames->real_projective_plane)(gt:IsTruncMap 1 g)
 (w:f o M.flag_axis W.frames_at == g o M.flag_diagonal W.frames_at).
Let l:W.marked_overlap->real_projective_plane:=Pushout_rec _ f g w.
Local Opaque polar_frame_plane chart_on_frames IsTruncMap.
(** Read the base map and its equivalence on a frame fiber from the same
    term. This preserves the universe instances of the plane and its
    universal frame bundle. *)
Local Ltac chart_data t a k:=
 let term:=eval cbv beta iota zeta delta [f K.marked proj1 proj2] in (fun w:W.frames_at t=>f ((t;w);a)) in
 lazymatch term with fun w=>@equiv_fun _ _ ?p (@exist _ _ ?b (@equiv_fun _ _ ?e w)) => k b e end.
Local Definition axial_truncated:IsTruncMap 1 f.
Proof.
 let f':=eval cbv beta zeta delta [f K.marked proj1 proj2] in f in
 lazymatch f' with fun w=>@equiv_fun _ _ ?p _ =>
  let tp:=type of p in lazymatch tp with ?X <~> _ => let Xs:=eval hnf in X in lazymatch Xs with @sig _ ?Y =>
  simple refine (PlaneLegTruncation.PlaneLegTruncation.bounded W.frames_at W.R.axes Y
    (fun t a=>ltac:(chart_data t a ltac:(fun b e=>exact b)))
    (fun t a=>ltac:(chart_data t a ltac:(fun b e=>exact e))) p _)
 end end end.
 apply polar_forget_truncated.
 exact (@istrunc_sigma _ _ _ (torsors_one_type _) (fun T=>@istrunc_succ 0 _ (M.axes_set T))).
Defined.
Local Definition first_trunc:IsTruncMap 1 (l o pushl):=axial_truncated.
Local Definition second_trunc:IsTruncMap 1 (l o pushr):=gt.
Definition polarized:=W.marked_delooping l first_trunc second_trunc.
End PolarSpan.
End MarkedPlaneDelooping.

