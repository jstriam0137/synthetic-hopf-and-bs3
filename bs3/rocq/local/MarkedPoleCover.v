From HoTT Require Import Basics Types HSet Truncations HFiber.
Require Import ProjectivePlane SpinAxis UniversalAxis PolarAssembly.
Require OctahedralFrames.
Local Open Scope path_scope.
Local Unset Universe Minimization ToSet.
Module MarkedPoleCover.
Module W := OctahedralFrames.OctahedralFrames.
Module R := W.R.
Section Axis.
Context `{Univalence} (ax:forall T:R.base, R.axes T -> polar_chart (W.sphere T) (W.reflection T)).
Local Definition A := W.coordinate_axis_frames.
Definition marked (x:A) : polar_frame_total :=
  ((ax x.1.1 x.2).1;chart_on_frames (ax x.1.1 x.2) x.1.2).
Definition labels (x:A) : two_point_sets := (marked x).1.1.
Definition oriented := {w:W.octahedral_frames & R.vertices w.1}.
Definition forget (x:oriented) : A := (x.1;R.forget_sign x.1.1 x.2).
Context (ends:forall T i, R.signs T i <~> (ax T i).1.1.1).
Definition orient (x:oriented) : (labels (forget x)).1 := ends _ _ (x.2;1).
Definition all_orientations : {x:A & (labels x).1} <~> oriented.
Proof.
  refine (_ oE equiv_functor_sigma_id (fun x:A=>(ends x.1.1 x.2)^-1%equiv)).
  refine (_ oE (equiv_sigma_assoc (fun w:W.octahedral_frames=>R.axes w.1)
    (fun x:A=>R.signs x.1.1 x.2))^-1).
  exact (equiv_functor_sigma_id (fun w:W.octahedral_frames=>(equiv_fibration_replacement (R.forget_sign w.1))^-1%equiv)).
Defined.
End Axis.
End MarkedPoleCover.
