From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Spheres BAut.Bool.
From HoTT.Universes Require Import BAut.
Require OctahedralFrames RotationDegree.
Require Import HopfSpinLift SignedCancellation.
Local Open Scope path_scope.
Module RotationSpin.
Module W := OctahedralFrames.OctahedralFrames.
Module R := W.R.
Module D := RotationDegree.RotationDegree.
Definition degree `{Univalence} (T:R.base) : Tr 0 (W.sphere T -> spin_coeff) :=
 D.component (@tr 2 (Sphere 2)) T.
Definition charts `{Univalence} (T:R.base) :
 merely {e:W.sphere T <~> Sphere 2 & degree T=tr (tr o e)} := D.component_charts _ T.
Definition norm `{Univalence} (T:R.base) (c:Tr 0 (W.sphere T->spin_coeff)) :
 Trunc_functor 0 (spin_norm (W.reflection T)) c = tr (fun _=>point HopfSpinLift.spin_loops).
Proof.
 revert c. simple refine (Trunc_ind _ _). intro f.
 pose proof (signed_loop_norm _ _ (W.sign_chart T) (R.shape_locally T) (pTr 3 (psphere 3))
  (@isconnected_pred 0 _ spin_loops_connected) (spin_coeff_loops o f)) as s.
 strip_truncations. apply (ap tr), path_forall. intro x.
 exact (ap (concat (spin_coeff_loops (f x))) (s x) @ concat_pV _).
Defined.
Definition kernel `{Univalence} (T:R.base) :
 merely (spin_lifts (W.sphere T) (W.reflection T) (degree T) <~> BAut Bool).
Proof.
 napply spin_fiberwise_kernel.
 - exact (Trunc_functor (-1) inverse (W.sphere_chart T)).
 - exact (norm T (degree T)).
Defined.
End RotationSpin.
