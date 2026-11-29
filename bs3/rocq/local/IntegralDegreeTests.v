From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
Require Import OrbitCohomology.
Require PolarDegreeTests PolarOrbitInput DeloopingFromOrbitCohomology SizedDegreeAssembly.
Local Set Universe Minimization ToSet.
Module IntegralDegreeTests.
Module S:=SimpleConnectivityAtChart.SimpleConnectivityAtChart.
Module D:=DeloopingFromOrbitCohomology.DeloopingFromOrbitCohomology.
Local Notation test:=SizedDegreeAssembly.SizedDegreeAssembly.test.
Local Notation low:=PolarDegreeTests.PolarDegreeTests.tests.
Local Opaque S.O.axial OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal
 S.O.R.rotation_group S.O.R.axes S.M.diagonals S.W.sphere S.W.reflection S.W.frames_at.
Local Ltac root_of t:=lazymatch t with ?f ?x=>root_of f | _=>t end.
Local Ltac flag_from t:=
 let tt:=type of t in
 lazymatch tt with prod (@test _ _ _ _ _ ?b _) _=>
 lazymatch b with @pushl' _ _ _ ?u ?v (?u ?j)=>exact j end end.
Section Geometry.
Context `{Univalence}(a:S.agreement).
Let tests:=low a.
Let j:=ltac:(flag_from tests).
Definition verified:D.degree_tests a.
Proof.
  simple refine (tr _).
  exists j.
  match goal with |- prod (@pushout_cohomology_test ?O ?P ?W ?l ?r ?b _) _=>
   let t:=type of tests in lazymatch t with prod (@test ?O' ?P' ?W' ?l' ?r' ?b' _) _=>
      let gl:=eval cbv beta zeta delta [D.projection S.projection] in l in
      let hl:=eval cbv beta zeta delta [S.projection] in l' in
      let hd:=root_of gl in let hd':=root_of hl in
      idtac "projection heads" hd hd';
      unify hd hd';
      unify gl hl;
      idtac "left projections aligned";
      let gr:=eval cbv beta zeta delta [S.W.forget_marks S.M.forget_marks] in r in
      let sr:=eval cbv beta zeta delta [S.W.forget_marks S.M.forget_marks] in r' in
      let hr:=root_of gr in let hr':=root_of sr in
      idtac "forget heads" hr hr';
      unify hr hr'; unify gr sr;
      idtac "forget projections aligned"
   end end.
  exact tests.
Defined.
End Geometry.
End IntegralDegreeTests.
