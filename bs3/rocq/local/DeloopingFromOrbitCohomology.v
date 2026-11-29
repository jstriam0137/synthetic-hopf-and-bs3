From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane PolarAssembly OrbitCohomology.
Require SimpleConnectivityAtChart FrameTopCohomology MarkedTopTests SmallOrbitPushout SmallCohomologyContraction.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module DeloopingFromOrbitCohomology.
Module S:=SimpleConnectivityAtChart.SimpleConnectivityAtChart.
Local Notation axial:=OctahedralPolarCharts.OctahedralPolarCharts.axial.
Local Notation diagonal:=OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal.
Local Ltac leg c first:=let t:=type of c in lazymatch t with
 IsConnected _ (@Pushout _ _ _ ?l ?r)=>lazymatch first with true=>exact l|false=>exact r end end.

Section Integral.
Context `{Univalence}(agreement:S.agreement).
Let sc:=S.connected agreement.
Definition projection:=ltac:(leg sc true).
Let r:=ltac:(leg sc false).
Let u:=ltac:(let t:=type of projection in lazymatch t with
 | forall _ : ?E, _=>let t':=eval cbv beta zeta delta [S.W.marked_overlap S.M.orbit_overlap] in E in
 lazymatch t' with @Pushout _ _ _ ?u ?v=>exact u end end).
Let v:=ltac:(let t:=type of projection in lazymatch t with
 | forall _ : ?E, _=>let t':=eval cbv beta zeta delta [S.W.marked_overlap S.M.orbit_overlap] in E in
 lazymatch t' with @Pushout _ _ _ ?u ?v=>exact v end end).
Let J:=ltac:(let t:=type of u in lazymatch t with ?A->_=>exact A end).
Definition base (j:J):=pushl' u v (u j).
Definition degree_tests:=merely {j:J & prod (pushout_cohomology_test projection r (base j) 2)
 (prod (pushout_cohomology_test projection r (base j) 3) (pushout_cohomology_test projection r (base j) 4))}.
Definition orbit_contraction (tests:degree_tests):Contr(Pushout projection r).
Proof.
 simple refine (Trunc_rec _ tests). intros [j [h2 [h3 h4]]].
 refine (SmallCohomologyContraction.SmallCohomologyContraction.contraction
   projection r (base j) (SmallOrbitPushout.SmallOrbitPushout.total projection) _ sc h2 h3 h4 _).
 - exact (FrameTopCohomology.FrameTopCohomology.pushout_dimension projection).
 - exact (MarkedTopTests.MarkedTopTests.fifth_test projection j (base j)).
Defined.

End Integral.
End DeloopingFromOrbitCohomology.
