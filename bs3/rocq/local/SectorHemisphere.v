From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require TriangleHemisphere AngularCapLift.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SectorHemisphere.
Section Geometry.
Context {N A D Q X:Type}(n:N)(s:A)(angular:Q->Join N D)(chart:X->Join A Q).
Local Notation family := (AngularCapLift.AngularCapLift.cover angular (joinl n)).
Local Notation forget := (AngularCapLift.AngularCapLift.map angular (joinl n)).
Context (cell:X->Join Unit family)(image:functor_join (fun _:Unit=>s) forget o cell==chart).
Local Notation big := (equiv_trijoin_twist N A D).
Definition projection := big^-1 o functor_join idmap angular o chart.
Definition lift : X->Join Unit (Join A D) :=
  TriangleHemisphere.TriangleHemisphere.lifted s (Q:=family) o cell.
Definition projects : projection == TriangleHemisphere.TriangleHemisphere.include n o lift.
Proof.
 intro x. refine (ap (big^-1 o functor_join idmap angular) (image x)^ @ _).
 refine (ap big^-1 (functor_join_compose (fun _:Unit=>s) forget (idmap:A->A) angular (cell x))^ @ _).
 exact (TriangleHemisphere.TriangleHemisphere.lands_in_half n s (angular o forget) pr2 (cell x)).
Defined.
End Geometry.
End SectorHemisphere.
