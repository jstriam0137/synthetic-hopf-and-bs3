From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane UniversalAxis FlagAngleTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module AngleAtPoles.
Module A:=FlagAngleTransport.FlagAngleTransport.
Definition three_sections {X Y Z W R:Type}(e:X<~>Y)(k:Y<~>Z)(j:Z<~>W)(read:X->R)(x:X):
 ap read (eissect ((j oE k) oE e) x)=
 ap ((read o e^-1) o k^-1) (eissect j (k(e x))) @ ap read (eissect (k oE e) x).
Proof.
 change (eissect ((j oE k) oE e) x) with (ap e^-1 (ap k^-1 (eissect j (k(e x))) @ eissect k (e x)) @ eissect e x).
 change (eissect (k oE e) x) with (ap e^-1 (eissect k (e x)) @ eissect e x).
 rewrite !ap_pp. rewrite (ap_compose k^-1 (read o e^-1)), (ap_compose e^-1 read).
 apply concat_pp_p.
Defined.
Section Labels.
Context `{Univalence}(T:two_point_sets).
Local Notation V:=(trunctype_type T.1).
Definition pole (b:Bool):Susp V:=if b then North else South.
Let k:Susp V<~>Join Bool V:=(equiv_join_susp V)^-1.
Definition endpoint (perm:V<~>V)(b:Bool):A.angle T perm (joinl b)=polar_radius T (pole b).
Proof. destruct b.
 - exact (ap (polar_radius T) (eissect (k oE emap Susp perm) North)).
 - exact (ap (polar_radius T) (eissect (k oE emap Susp perm) South)).
Defined.
Definition change {f g:V<~>V}(p:f=g)(b:Bool):
 ap (fun e=>A.angle T e (joinl b)) p @ endpoint g b=endpoint f b.
Proof. destruct p. apply concat_1p. Defined.
Definition north (C:Type)(j:Join Bool V<~>C)(perm:V<~>V):
 ap (polar_radius T) (eissect ((j oE k) oE emap Susp perm) North) =
 ap (A.angle T perm) (eissect j (joinl true)) @ endpoint perm true.
Proof. apply three_sections. Defined.
Definition south (C:Type)(j:Join Bool V<~>C)(perm:V<~>V):
 ap (polar_radius T) (eissect ((j oE k) oE emap Susp perm) South) =
 ap (A.angle T perm) (eissect j (joinl false)) @ endpoint perm false.
Proof. apply three_sections. Defined.
End Labels.
End AngleAtPoles.
