From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts PolygonPolarChart.
Require HexagonChartOnFlag HexagonSourceAtChart NormalizedTourOnSource ExplicitDiagonalAnchor EquatorPermutations PolygonTourSigns.
Require ExplicitDiagonalTour.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalReading.
Local Notation Rbase:=RotationTorsors.RotationTorsors.base.
Local Notation axes:=RotationTorsors.RotationTorsors.axes.
Local Notation diagonals:=OctahedralOrbits.OctahedralOrbits.diagonals.
Local Opaque ap.
Local Definition family_path `{Univalence}(T:Rbase)(d:diagonals T):=ltac:(
 let same:=constr:(ExplicitDiagonalAnchor.ExplicitDiagonalAnchor.F.replacement T d) in
 let body:=eval hnf in same in lazymatch body with @ap _ _ _ _ _ ?p=>exact p end).
Local Transparent ap.
Section Flag.
Context `{Univalence}(T:Rbase)(i:axes T)(d:diagonals T).
Local Opaque ExplicitDiagonalAnchor.ExplicitDiagonalAnchor.F.cap.
Let explicit_certificate:=ltac:(
 let proved:=constr:(ExplicitDiagonalTour.ExplicitDiagonalTour.explicit_certificate T i d) in
 let p:=constr:(family_path T d) in
 let pt:=type of p in let ct:=type of proved in
 let rec head x:=lazymatch x with ?f ?v=>head f|_=>x end in
 lazymatch pt with _ = ?fam=>let c1:=head fam in
 lazymatch ct with @FlagCertificateComparison.FlagCertificateComparison.certificate _ _ _ _ _ ?chart _=>
 let ch:=eval cbv beta iota zeta in chart in
 lazymatch ch with ?sg ?ua ?Z ?C ?X ?a ?r ?cap ?cm ?arc ?tour=>
 let c2:=head cap in unify c1 c2;exact proved end end end).
Local Ltac reading k:=let t:=type of explicit_certificate in
 lazymatch t with @FlagCertificateComparison.FlagCertificateComparison.certificate
   _ _ _ _ _ _ (?normalized ?src (?marked ?src' ?labels ?map ?ends))=>k map ends end.
Definition read:=ltac:(reading ltac:(fun map ends=>exact map)).
Definition ray:=ltac:(reading ltac:(fun map ends=>exact ends)).
Local Opaque ChartMonodromy.polar_projection_commutes ExplicitDiagonalFamily.ExplicitDiagonalFamily.cap.
(** Generalize the entire equivalence family in the actual signed chart.
    This changes both its cap and its cap monodromy along the same path. *)
Local Opaque signed_tour_chart.
Local Ltac coordinates k:=let t:=type of explicit_certificate in
 lazymatch t with @FlagCertificateComparison.FlagCertificateComparison.certificate _ _ _ _ _ ?c _=>
 let normalized:=eval cbv beta iota zeta in c in
 lazymatch normalized with ?signed ?ua ?Z ?C ?X ?a ?r ?cap ?comm ?arc ?tour=>
 let cm:=eval cbv beta iota zeta in comm in
 lazymatch cm with ?mon ?u ?D ?I ?U ?S ?E ?f ?b ?q ?uq ?qs ?h=>
 lazymatch cap with ?family ?base=>
 k signed mon ua Z C X a r family base arc tour u D I U S E b q uq qs h end end end end.
Let build:=ltac:(coordinates ltac:(fun signed mon ua Z C X a r family base arc tour u D I U S E b q uq qs h=>
 let F:=type of family in
 exact (fun e:F=>@signed ua Z C X a r (e base)
  (@mon u D I U S E (fun t x=>e t x) b q uq qs h) arc tour))).
Let change:=ltac:(coordinates ltac:(fun signed mon ua Z C X a r family base arc tour u D I U S E b q uq qs h=>
 let p:=constr:(family_path T d) in let t:=type of p in lazymatch t with _ = ?g=>
   let rec head x:=lazymatch x with ?f ?v=>head f|_=>x end in
   let old:=head g in let fixed:=head family in unify old fixed;exact p end)).
Let at_cap:=ap build change.
(** Transport the marked reading along the cap replacement.  Taking both
    chart endpoints from the same equality retains its universe instance. *)
Local Opaque FlagCertificateComparison.FlagCertificateComparison.certificate.
Let rechart:=ltac:(let t:=type of explicit_certificate in let eqty:=type of at_cap in
 lazymatch eqty with ?original = ?explicit=>lazymatch t with ?family ?c ?target=>
 exact (@transport _ (fun chart=>family chart target) explicit original at_cap^) end end).
Let input:ltac:(let t:=type of rechart in lazymatch t with ?P -> _=>exact P end).
Proof.
 try (let t:=type of explicit_certificate in
 lazymatch goal with |- ?G=>let P:=eval cbv beta iota zeta in G in lazymatch P with ?F ?c ?u=>
 lazymatch t with ?F' ?c' ?u'=>
 let x:=eval cbv beta iota zeta delta [build] in c in
 let y:=eval cbv beta iota zeta in c' in
 lazymatch x with ?h ?l1 ?l2 ?l3 ?l4 ?l5 ?l6 ?l7 ?l8 ?l9 ?l10=>
 lazymatch y with ?h' ?m1 ?m2 ?m3 ?m4 ?m5 ?m6 ?m7 ?m8 ?m9 ?m10=>
 unify h h' end end end end end).
 exact explicit_certificate.
Defined.
Definition certificate:=rechart input.
End Flag.
End ExplicitDiagonalReading.
