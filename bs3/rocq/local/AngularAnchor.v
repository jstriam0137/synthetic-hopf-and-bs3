From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane UniversalAxis SpinAxis PolygonMarkedChart.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module AngularAnchor.
Local Notation radius_value:=PolygonMarkedChart.radius_value.
Definition recenter_cross {X:Type}{base k:X}(h:base=base)(n s:base=k)(c:h@n=s):
 h@(n@n^)=s@n^ :=
 concat_p_pp h n n^ @ ap (fun u=>u@n^) c.
Definition standard `{Univalence}(T:two_point_sets):polar_halfturn T @ polar_radius T North = polar_radius T South :=
 ap (concat (polar_halfturn T)) (radius_value T North)^ @
 recenter_cross (polar_halfturn T) (axis_meridian _ North) (axis_meridian _ South) (UniversalAxis.halfturn_crosses T) @
 radius_value T South.
Section Semicircles.
Universe i.
Context `{Univalence}(T:two_point_sets@{i Set Set Set})(C:Set)(m:merely(Sphere@{Set} 1=C:>Set))(a:C->C)
 (f:forall y:C,C<~>Susp T.1)(north:forall y,f y y=North)(south:forall y,f y (a y)=South)(v:C).
Let b0:=polar_semicircle_class T C m a f north south.
Let e:C<~>polar_circle b0:=polar_semicircle_chart T C m a f north south.
Let rr:=polar_radius T.
Local Opaque polar_semicircle_chart polar_radius polar_semicircle_class.
Let cr:polar_halfturn T @ e v=e(a v):=polar_semicircle_antipode T C m a f north south v.
Let coord:forall y,e y @ (e v)^=rr (f v y):=marked_angular_coordinate T C m a f north south v.
Let n:e v@(e v)^=rr North:=coord v @ ap rr (north v).
Let s:e(a v)@(e v)^=rr South:=coord (a v) @ ap rr (south v).
Local Opaque marked_angular_coordinate polar_semicircle_antipode recenter_cross.
Let source:=polar_halfturn T @ ((e v)@(e v)^).
Let target:=rr South.
Let step1:source=e(a v)@(e v)^:=recenter_cross (polar_halfturn T) (e v) (e(a v)) cr.
Let step2:=ap (fun z:polar_circle (T;point (polar_coeff T))=>polar_halfturn T @ z) n.
Let leftpath:source=target:=step1 @ s.
Let rightpath:source=target:=step2 @ standard T.
Definition marked_cross:leftpath=rightpath.
Proof.
 Local Transparent polar_semicircle_antipode marked_angular_coordinate polar_semicircle_chart polar_semicircle_class recenter_cross.
 unfold leftpath,rightpath,step1,step2,cr,n,s,coord,standard,polar_semicircle_antipode,marked_angular_coordinate.
 unfold source,target,e,polar_semicircle_chart,b0,polar_semicircle_class.
 generalize (UniversalAxis.common_at T C m a f north south v).
 generalize (UniversalAxis.common_signs T C m a f north south).
refine (paths_ind_r _ _ _). cbn [internal_paths_rew_r].
 lazymatch goal with |- context [@recenter_cross _ _ _ _ ?u ?w _] =>
 change u with (UniversalAxis.read_meridian T C (UniversalAxis.signs_at T C f v) v);
 change w with (UniversalAxis.read_meridian T C (UniversalAxis.signs_at T C f v) (a v)) end.
 generalize (UniversalAxis.chart_meridian T C f v (a v)).
 generalize (UniversalAxis.chart_meridian T C f v v).
 generalize (UniversalAxis.read_meridian T C (UniversalAxis.signs_at T C f v) v).
 generalize (UniversalAxis.read_meridian T C (UniversalAxis.signs_at T C f v) (a v)).
intros S N hn hs. revert S hs. refine (paths_ind_r _ _ _). revert N hn. refine (paths_ind_r _ _ _). cbn [internal_paths_rew_r].
 generalize (north v),(south v). generalize (f v v),(f v (a v)).
 intros x y h k. revert x h. refine (paths_ind_r _ _ _). revert y k. refine (paths_ind_r _ _ _). cbn.
 hott_simpl. rewrite ap_V, concat_p_Vp. reflexivity.
Defined.
End Semicircles.
End AngularAnchor.
