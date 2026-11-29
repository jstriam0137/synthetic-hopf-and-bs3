From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis SpinAxis PolarAssembly.
Require PolarEndpointMarks TwoMarkedCharts NormalizeMarkedChart SwitchedChartAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CalibratedChartAgreement.
Module M:=TwoMarkedCharts.TwoMarkedCharts.
Module N:=NormalizeMarkedChart.NormalizeMarkedChart.
Module I:=PolarEndpointMarks.PolarEndpointMarks.
Module S:=SwitchedChartAnchor.SwitchedChartAnchor.
Section Readings.
Universe u.
Context `{Univalence}{X:Set}(r:X->X)(src:Bool->X)(move:r(src true)=src false)(conn:IsConnected(Tr 1) X).
Let smallbase (i:I.index):polar_base@{u Set Set Set}:=I.base i.
Let index:=ltac:(let t:=type of smallbase in lazymatch t with ?D -> _ =>exact D end).
Local Notation base:=smallbase.
Let Y (i:index):Set:=polar_sphere(base i).
Let dst (i:index)(z:Bool):Y i:=N.dst i z.
Let R:=M.maps Y src dst.
Definition sw (i:index):polar_sphere(base i)<~>polar_sphere(base i):=
 equiv_functor_join (polar_swap (base i).1) equiv_idmap.
Definition commutes (i:index)(z:polar_sphere(base i)):
 sw i (polar_antipode (base i) z)=polar_antipode (base i)(sw i z):=
 (functor_join_compose (polar_swap (base i).1) (concat (polar_halfturn (base i).1))
   (polar_swap (base i).1) idmap z)^ @
 functor_join_compose (polar_swap (base i).1) idmap (polar_swap (base i).1) (concat(polar_halfturn (base i).1)) z.
Definition switch (a:R):R:=(a.1;(sw a.1 oE a.2.1;fun z=>ap (sw a.1) (a.2.2 z))).
Definition action (a:R):=a.2.1 o r == polar_antipode(base a.1) o a.2.1.
Definition anchored (a:R)(c:action a):=ap a.2.1 move @ a.2.2 false =
 c(src true) @ ap (polar_antipode(base a.1)) (a.2.2 true) @ I.link a.1.
Definition switch_action (a:R)(c:action a):action (switch a):=
 fun x=>ap (sw a.1)(c x) @ commutes a.1 (a.2.1 x).
Definition switched (a:R)(c:action a)(coherent:anchored a c):anchored (switch a) (switch_action a c).
Proof.
 pose (p:=S.square r (polar_antipode(base a.1)) (sw a.1) (commutes a.1) a.2.1 c
  (src true) (src false) move (N.dst a.1 true) (N.dst a.1 false) (I.link a.1) (a.2.2 true) (a.2.2 false) coherent 1 1
   (S.at_equator (base a.1) _ _ a.1.2.2.2.2)).
 unfold anchored,switch_action,switch. cbn [pr1 pr2]. 
 refine (_ @ p @ _); rewrite ?concat_p1; reflexivity.
Defined.
Definition chart (a:R)(c:action a):polar_chart X r:=(base a.1;(a.2.1;c)).
Definition agree (a d na nd:R)(c:action a)(e:action d)(ca:anchored a c)(cd:anchored d e)
 (left:a=na)(right:d=nd)(normalized:na=switch nd)(w:axis_frames r):
 chart_to_plane (chart a c) w = chart_to_plane (chart (switch d) (switch_action d e)) w.
Proof.
 refine (M.compare base r src move conn dst I.link a (switch d)
   (left @ normalized @ (ap switch right)^) c (switch_action d e) ca (switched d e cd) w).
Defined.
End Readings.
End CalibratedChartAgreement.
