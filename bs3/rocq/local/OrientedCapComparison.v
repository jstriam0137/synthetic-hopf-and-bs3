From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import UniversalAxis PolarAssembly FlagFrameIsotopy ProjectivePlane.
Require FlagAngleTransport OrientedDiagonalChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module OrientedCapComparison.
Local Notation based := FlagAngleTransport.FlagAngleTransport.based.
Local Notation angle := FlagAngleTransport.FlagAngleTransport.canonical.
Local Notation coord := OrientedDiagonalChart.OrientedDiagonalChart.coordinate.
Local Notation oriented := OrientedDiagonalChart.OrientedDiagonalChart.oriented.
Local Notation swap := OrientedDiagonalChart.OrientedDiagonalChart.switch_poles.

Section Cells.
Context `{Univalence} {T U:two_point_sets}(p:T=U) {X:Type}
  (f:X->Join T.1 (Join Bool T.1))(g:X->Join U.1 (Join Bool U.1)).
Local Notation V := (trunctype_type U.1).
Local Notation turn := (equiv_trijoin_twist Bool V V).
Local Notation flip := (equiv_functor_join (equiv_idmap:Bool<~>Bool) (equiv_join_sym V V)).
Local Notation relabel := (FlagAngleTransport.FlagAngleTransport.labels_change p).
Definition axial_geometry (x:X):flag_normal_sphere U := turn^-1 (functor_join relabel (functor_join idmap relabel) (f x)).
Definition diagonal_geometry (x:X):flag_normal_sphere U := flip^-1 (turn^-1 (g x)).
Local Definition axial_image (x:X) :
 transport polar_sphere (ap based p) (functor_join idmap (angle T) (f x)) = coord U _ (angle U) (axial_geometry x) :=
 FlagAngleTransport.FlagAngleTransport.transported_sphere p (f x) @
   ap (functor_join idmap (angle U)) (eisretr turn _)^.
Local Definition diagonal_image (x:X) :
 oriented U _ (angle U) (diagonal_geometry x)=swap (based U) (functor_join idmap (angle U) (g x)).
Proof.
  apply (ap (swap (based U))).
  exact (ap (coord U _ (angle U)) (eisretr flip _) @ ap (functor_join idmap (angle U)) (eisretr turn _)).
Defined.
Definition compare_geometry (coherent:axial_geometry==diagonal_geometry)(x:X) :
 transport polar_sphere (ap based p) (functor_join idmap (angle T) (f x)) =
  swap (based U) (functor_join idmap (angle U) (g x)) :=
  axial_image x @ ap (coord U _ (angle U)) (coherent x) @
   OrientedDiagonalChart.OrientedDiagonalChart.oriented_isotopy U _ (angle U) (diagonal_geometry x) @
    diagonal_image x.
End Cells.

Section Actual.
Context `{Univalence} {T U:two_point_sets}(p:T=U) {X:Type}{r:X->X}
  (a d:polar_chart X r)(p_a:a.1=based T)(p_d:d.1=based U)
  (f:X->Join T.1 (Join Bool T.1))(g:X->Join U.1 (Join Bool U.1))
  (mark_a:forall x,transport polar_sphere p_a (a.2.1 x)=functor_join idmap (angle T) (f x))
  (mark_d:forall x,transport polar_sphere p_d (d.2.1 x)=functor_join idmap (angle U) (g x)).
Definition base_path : a.1=d.1 := p_a @ ap based p @ p_d^.
Local Definition switch_transport {b c:polar_base}(q:b=c)(x:polar_sphere b):
 transport polar_sphere q (swap b x)=swap c (transport polar_sphere q x).
Proof. destruct q. reflexivity. Defined.
Definition normalized_chart_comparison
  (h:axial_geometry p f == diagonal_geometry g)(x:X) :
 transport polar_sphere base_path (a.2.1 x) = (OrientedDiagonalChart.OrientedDiagonalChart.switch d).2.1 x.
Proof.
  refine (transport_pp polar_sphere (p_a @ ap based p) p_d^ _ @ _).
  refine (ap (transport polar_sphere p_d^) _ @ transport_Vp polar_sphere p_d _).
  refine (transport_pp polar_sphere p_a (ap based p) _ @ ap (transport polar_sphere (ap based p)) (mark_a x) @ _).
  exact (compare_geometry p f g h x @ ap (swap (based U)) (mark_d x)^ @ (switch_transport p_d (d.2.1 x))^).
Defined.
End Actual.
End OrientedCapComparison.
