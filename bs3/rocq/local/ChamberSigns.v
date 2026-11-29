From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells FlagDisk FlagParity SignedFlags.
Require RotationDegree FlagOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberSigns.
Module D:=RotationDegree.RotationDegree.
Module R:=D.R.
Module F:=FlagOrbits.FlagOrbits.
Section Signs.
Context `{Univalence}.
Local Instance car_fin(T:R.base):Finite T.1.1.
Proof. destruct T as [T p]. strip_truncations. destruct p. exact F.rotations_finite. Defined.
Local Instance axes_fin(T:R.base):Finite (R.axes T).
Proof. destruct T as [T p]. strip_truncations. destruct p. exact F.origin_axes. Defined.
Local Instance oriented_fin (T:R.base)(d:F.chambers T):Finite (D.oriented T d).
Proof.
 unfold D.oriented. apply finite_sigma;[exact _|]. intro k. apply finite_forall;[exact _|].
 intro t. apply finite_decidable_hprop;exact _.
Defined.
Definition positive(T:R.base)(d:F.chambers T):Bool:=
 if decidable_merely_finite (D.oriented T d) then true else false.
Definition positive_spec (T:R.base)(d:F.chambers T):(positive T d=true)<->merely(D.oriented T d).
Proof. unfold positive. destruct (decidable_merely_finite (D.oriented T d)) as [p|n];split;first [exact(fun _=>p)|reflexivity|discriminate|contradiction]. Defined.
Local Definition choose_axis (c:flag_triangle full_presentation)(p:odd_chamber c=false):
 {k:SignedFlags.Axis & D.bare_det c k=true}.
Proof. destruct c as [[]|[]]; first [exists x0;reflexivity|exists x1;reflexivity|exists x2;reflexivity|discriminate p]. Defined.
Local Definition nsign (c:flag_triangle full_presentation):=negb(odd_chamber c).
Definition number_sign (c:flag_triangle full_presentation):positive R.origin (D.frame_equiv c)=nsign c.
Proof.
 assert (m:(positive R.origin (D.frame_equiv c)=true)<->(odd_chamber c=false)).
 { split.
   - intro p. pose proof (fst (positive_spec _ _) p) as k. strip_truncations.
     destruct k as [j h]. apply (D.det_parity c (D.enum_axes^-1 j)).
     refine ((D.det_beta c (D.enum_axes^-1 j))^ @ _).
     rewrite eisretr, <- D.frame_beta. exact (h R.identity).
   - intro p. apply (snd (positive_spec _ _)). destruct (choose_axis c p) as [k h]. apply tr. exists (D.enum_axes k).
     intro t. rewrite D.frame_beta.
     exact (D.determinant_at t _ _ @ D.det_beta c k @ h). }
 unfold nsign. generalize dependent (odd_chamber c). generalize (positive R.origin (D.frame_equiv c)).
 intros [] [] [p q]; first [reflexivity|exact (p 1)|exact (q 1)|exact (p 1)^|exact (q 1)^].
Defined.
End Signs.
End ChamberSigns.
