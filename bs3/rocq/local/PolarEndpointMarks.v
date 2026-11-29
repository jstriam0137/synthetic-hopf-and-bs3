From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension.
Require Import ProjectivePlane UniversalAxis AngularAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolarEndpointMarks.
Section Marks.
Context `{Univalence}.
Definition marks (T:two_point_sets):=
 {k:polar_coeff T & {n:point (polar_coeff T)=k & {s:point (polar_coeff T)=k & polar_halfturn T@n=s}}}.
Definition marks_contract (T:two_point_sets):Contr(marks T).
Proof.
 pose (X:={k:polar_coeff T & point (polar_coeff T)=k}).
 pose (K:=fun x:X=>{s:point (polar_coeff T)=x.1 & polar_halfturn T @ x.2 = s}).
 refine (@contr_equiv' _ _ (equiv_sigma_assoc (fun k:polar_coeff T=>point (polar_coeff T)=k) K)^-1%equiv _).

Defined.
Definition index:={T:two_point_sets & marks T}.
Definition base (i:index):polar_base:=(i.1;i.2.1).
Definition north (i:index):polar_sphere(base i):=joinr i.2.2.1.
Definition south (i:index):polar_sphere(base i):=joinr i.2.2.2.1.
Definition link (i:index):polar_antipode (base i) (north i)=south i:=ap joinr i.2.2.2.2.
Definition normalized (T:two_point_sets):marks T:=
 (point(polar_coeff T);(polar_radius T North;(polar_radius T South;AngularAnchor.AngularAnchor.standard T))).
Definition along {T U:two_point_sets}(q:T=U)(a:marks T)(b:marks U):(T;a)=(U;b):>index :=
 path_sigma' marks q (@path_contr _ (marks_contract U) _ b).
End Marks.
End PolarEndpointMarks.
