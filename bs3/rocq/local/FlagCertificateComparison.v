From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require Import UniversalAxis SpinAxis ProjectivePlane PolarAssembly.
Require NormalizedMarkedRays OrientedDiagonalChart CalibratedChartAgreement.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagCertificateComparison.
Module N:=NormalizedMarkedRays.NormalizedMarkedRays.
Module K:=CalibratedChartAgreement.CalibratedChartAgreement.
Module D:=OrientedDiagonalChart.OrientedDiagonalChart.
Section Comparison.
Universe i.
Context `{Univalence}{X:Set}(r:X->X)(src:Bool->X)(move:r(src true)=src false)
 (conn:IsConnected (Tr 1) X).
Local Notation labels:=two_point_sets@{i Set Set Set}.
Context {T U:labels}(p:T=U)(f:X<~>Join T.1(Join Bool T.1))(g:X<~>Join U.1(Join Bool U.1))
 (h:N.C.axial_geometry p f==N.C.diagonal_geometry (U:=U) g)
 (n:forall b,f(src b)=joinr(joinl b))(d:forall b,g(src b)=joinr(joinl b))
 (at_ray:forall b,h(src b)=N.R.axial_ray p b (n b) @ (N.R.diagonal_ray b (d b))^).
Local Opaque N.N.in_normalized N.marked K.M.maps K.N.dst K.I.base
  N.C.axial_geometry N.C.diagonal_geometry N.R.axial_ray N.R.diagonal_ray.
Let middle:=@N.middle H X src T U p f g h n d at_ray.
Let left:=ltac:(let t:=type of middle in lazymatch t with ?l = _=>exact l end).
Let right:=ltac:(let t:=type of middle in lazymatch t with _ = ?s ?src ?v=>exact v end).
Let maps:=ltac:(let t:=type of left in exact t).
Local Definition switch_chart (m:maps)(a:K.action r src m):
 K.chart r src (K.switch src m) (K.switch_action r src m a)
 =D.switch (K.chart r src m a).
Proof. reflexivity. Defined.
Definition certificate (c:polar_chart X r)(normalized:maps):=
 {m:maps & {a:K.action r src m &
  (K.anchored r src move m a * ((K.chart r src m a=c) * (m=normalized)))%type}}.

Definition change_presentation {c c':polar_chart X r}{m m':maps}
 (chart_path:c=c')(normal_path:m=m')(a:certificate c m):certificate c' m'.
Proof. destruct chart_path,normal_path. exact a. Defined.
Local Opaque chart_to_plane K.chart K.anchored K.action D.switch K.switch K.switch_action.

(** The marked tour certificates identify both original polar charts.
    The geometric ray computation identifies their normalized coordinates. *)
Definition compare (c e:polar_chart X r)(a:certificate c left)(b:certificate e right)
 (w:axis_frames r):chart_to_plane c w=chart_to_plane (D.switch e) w.
Proof.
 destruct a as [x [xa [anchor [original normal]]]].
 destruct b as [y [ya [anchor' [original' normal']]]].
 destruct original,original'.
 refine (_ @ ap (fun u=>chart_to_plane u w) (switch_chart y ya)).
 exact (K.agree r src move conn x y left right xa ya anchor anchor' normal normal'
    middle w).
Defined.
End Comparison.
End FlagCertificateComparison.
