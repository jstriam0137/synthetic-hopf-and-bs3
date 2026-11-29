From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
From HoTT.Homotopy Require Import Suspension.
Require RotationTorsors OctahedralOrbits.
Require Import TorsorCoordinates SignedFlags SignedAntipode SpinAxis HopfSpinLift
  CoverSpan CoverCocone FiniteOrbitDelooping ProjectivePlane.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module OctahedralFrames.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.

Definition sphere (T : R.base) := signed_axis_sphere (R.axes T) (R.signs T).
Definition sphere_at_origin `{Univalence} : sphere R.origin <~> Sphere 2 :=
  signed_axis_sphere_three oE equiv_path _ _
    (ap (fun s : R.signed_shape => signed_axis_sphere s.1 s.2) R.shape_at_origin).
Definition sign_chart `{Univalence} (T : R.base) (i : R.axes T) : merely (R.signs T i <~> Bool).
Proof. destruct T as [T p]. revert i. strip_truncations. destruct p. intro i. exact (tr (R.signs_at_origin i)). Defined.
Definition reflection `{Univalence} (T : R.base) : sphere T <~> sphere T :=
  signed_axis_antipode (R.axes T) (R.signs T) (sign_chart T).
Definition frames_at `{Univalence} (T : R.base) := axis_frames (reflection T).
Definition octahedral_frames `{Univalence} := M.frames frames_at.
Definition coordinate_axis_frames `{Univalence} := M.axial frames_at.
Definition diagonal_frames `{Univalence} := M.diagonal_frames frames_at.
Definition flagged_frames `{Univalence} := M.flags frames_at.

Local Definition sphere_chart `{Univalence} (T : R.base) : merely (sphere T = Sphere 2 :> Type).
Proof.
  destruct T as [T p]. strip_truncations. destruct p. exact (tr (path_universe_uncurried sphere_at_origin)).
Defined.
Definition sphere_connected `{Univalence} (T : R.base) : IsConnected (Tr 1) (sphere T).
Proof. pose proof (sphere_chart T) as e. strip_truncations. rewrite e. apply isconnected_sn. Defined.

Definition frames_connected `{Univalence} : IsConnected (Tr 0) octahedral_frames.
Proof.
  refine (@isconnected_sigma (Tr 0) R.base frames_at (torsors_connected _) _). intro T.
  refine (@isconnected_sigma (Tr 0) (sphere T) _ (isconnected_pred 0 _ (H:=sphere_connected T)) _).
  intro x. unfold axis_direction.
  exact (@isconnected_paths _ 0 _ (@isconnected_trunc (sphere T) 1 2 (sphere_connected T)) _ _).
Defined.

(** The 2-connected cover of a frame is the 2-connected cover of the
    underlying flag sphere. The two comparisons use only the truncation
    of the tangent circles and of paths in the rotation torsor space. *)
Definition forget_direction `{Univalence} (T : R.base) : frames_at T -> sphere T := pr1.
Definition tangent_projection_truncated `{Univalence} (T : R.base) : IsTruncMap 1 (forget_direction T).
Proof. intro x. napply (istrunc_equiv_istrunc _ (hfiber_fibration x _)). exact _. Defined.
Definition frame_inclusion `{Univalence} (T : R.base) : frames_at T -> octahedral_frames :=
  @exist _ frames_at T.
Definition frame_inclusion_truncated `{Univalence} (T : R.base) : IsTruncMap 0 (frame_inclusion T).
Proof.
  intros [U w]. napply (istrunc_equiv_istrunc _ (ProjectivePlane.fiber_inclusion_fiber frames_at T U w)^-1).
  exact (@istrunc_paths R.base 0 (torsors_one_type _) T U).
Defined.
Definition frame_cover_comparison `{Univalence} (w : octahedral_frames) :
  cover2_family octahedral_frames (tr w) <~> cover2_family (sphere w.1) (tr w.2.1).
Proof.
  destruct w as [T w]. refine (cover2_equiv (forget_direction T) (tangent_projection_truncated T) (tr w) oE _).
  exact (cover2_equiv (frame_inclusion T) (fun z => @istrunc_succ 0 _ (frame_inclusion_truncated T z)) (tr w))^-1%equiv.
Defined.
Definition frame_cover_sphere `{Univalence} (w : octahedral_frames) :
  merely (cover2_family octahedral_frames (tr w) <~> Sphere 3).
Proof.
  refine (Trunc_functor (-1) (fun e => e oE frame_cover_comparison w) _).
  generalize w.2.1. pose proof (sphere_chart w.1) as e. strip_truncations. rewrite e. intro x.
  pose proof (merely_path_is0connected (Sphere 2) North x) as p. strip_truncations.
  destruct p. exact (tr spin_fiber_at_truncation).
Defined.

(** All four maps of the marked covers and their common map into the
    fifth space are now defined. To obtain a delooping from this diagram
    it remains to construct the maps to RP² and contract its pushout. *)
Definition marked_overlap `{Univalence} := M.orbit_overlap frames_at.
Definition forget_marks `{Univalence} : marked_overlap -> octahedral_frames := M.forget_marks frames_at.
Definition marked_delooping `{Univalence} (l : marked_overlap -> real_projective_plane)
  (la : IsTruncMap 1 (l o pushl)) (ld : IsTruncMap 1 (l o pushr))
  (ct : Contr (Pushout l forget_marks)) :
  {B : pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)}.
Proof.
  refine (orbit_diagram_delooping (M.flag_axis frames_at) (M.flag_diagonal frames_at)
    (fun z => @istrunc_succ 0 _ (M.flag_axis_cover frames_at z))
    (fun z => @istrunc_succ 0 _ (M.flag_diagonal_cover frames_at z))
    l forget_marks la ld _ _ ct).
  - exact (fun z => @istrunc_succ 0 _ (M.axis_cover frames_at z)).
  - exact (fun z => @istrunc_succ 0 _ (M.diagonal_cover frames_at z)).
Defined.
End OctahedralFrames.
