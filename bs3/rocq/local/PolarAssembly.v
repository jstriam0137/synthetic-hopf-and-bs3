From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
Require OctahedralFrames OctahedralOrbits RotationTorsors.
Require Import ProjectivePlane TorsorCoordinates SpinAxis UniversalAxis.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

(** A polar chart describes one marked sphere in the universal family.
    Tangent frames then have a canonical map to RP². *)
Definition polar_chart `{Univalence} (V : Type) (a : V -> V) :=
{b : polar_base & let forget := fun w : axis_frames (polar_antipode b) => polar_frame_plane (b;w) in
   {e : V <~> polar_sphere b & e o a == polar_antipode b o e}}.
Definition chart_on_frames `{Univalence} {V : Type} {a : V -> V} (c : polar_chart V a) :
  axis_frames a <~> axis_frames (polar_antipode c.1).
Proof.
  refine (equiv_functor_sigma' c.2.1 (fun x => _)).
  refine (equiv_concat_r (ap tr (c.2.2 x)) _ oE _).
  exact (equiv_ap (equiv_O_functor (Tr 2) c.2.1) (tr x) (tr (a x))).
Defined.
Definition chart_to_plane `{Univalence} {V : Type} {a : V -> V} (c : polar_chart V a) (v : axis_frames a) :
  real_projective_plane := polar_frame_plane (c.1;chart_on_frames c v).

Module PolarAssembly.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Section Marks.
Context `{Univalence} (A : R.base -> Type) (small : forall T, IsHSet (A T)).
Local Definition index_type := {T : R.base & A T}.
Local Definition marked := {w : W.octahedral_frames & A w.1}.
Local Definition reorder : marked <~> {j : index_type & W.frames_at j.1}.
Proof.
  snapply equiv_adjointify.
  - intros [[T w] a]. exact ((T;a);w).
  - intros [[T a] w]. exact ((T;w);a).
  - intros [[T a] w]. reflexivity.
  - intros [[T w] a]. reflexivity.
Defined.
Context (chart : forall T, A T -> polar_chart (W.sphere T) (W.reflection T)).
Definition marking_to_plane (w : marked) := chart_to_plane (chart w.1.1 w.2) w.1.2.
Local Definition base_class (j : index_type) := (chart j.1 j.2).1.
Definition marking_truncated : IsTruncMap 1 marking_to_plane.
Proof.
  pose (e := equiv_functor_sigma_id (fun j : index_type => chart_on_frames (chart j.1 j.2)) oE reorder).
  simple refine (@istruncmap_compose 1 _ _ _ e (polar_restricted_frame_map index_type base_class) _ _).
  - refine (polar_restricted_frame_map_truncated index_type _ base_class).
    exact (@istrunc_sigma _ _ _ (torsors_one_type _) (fun T => @istrunc_succ 0 _ (small T))).
  - intro y. apply istrunc_contr.
Defined.
End Marks.

Section Assemble.
Context `{Univalence}
  (axial : forall T, R.axes T -> polar_chart (W.sphere T) (W.reflection T))
  (diagonal : forall T, M.diagonals T -> polar_chart (W.sphere T) (W.reflection T))
  (agree : forall T i d (w : W.frames_at T),
    chart_to_plane (axial T i) w = chart_to_plane (diagonal T d) w).
Definition left_map : W.marked_overlap -> real_projective_plane :=
  @Pushout_rec _ _ _ (M.flag_axis W.frames_at) (M.flag_diagonal W.frames_at) _
    (marking_to_plane R.axes axial) (marking_to_plane M.diagonals diagonal)
    (fun z => agree z.1.1 (fst z.2) (snd z.2) z.1.2).
Definition polar_diagram_delooping (c : Contr (Pushout left_map W.forget_marks)) :
  {B : pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)} :=
  W.marked_delooping left_map (marking_truncated R.axes M.axes_set axial)
    (marking_truncated M.diagonals M.diagonals_set diagonal) c.
End Assemble.
End PolarAssembly.
