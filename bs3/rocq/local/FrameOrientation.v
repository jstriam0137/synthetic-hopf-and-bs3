From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Circle Spheres.
From HoTT.Spaces.Finite Require Import Finite.
Require Import PlaneMonodromy HopfSpinLift SpinAxis FlagCells MarkedDimension.
Require FlagTopCochains RotationSpin OctahedralFrames FlagOrbits.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module FrameOrientation.
Module S:=RotationSpin.RotationSpin.
Module W:=S.W.
Module R:=W.R.
Module F:=FlagOrbits.FlagOrbits.
Module G:=FlagTopCochains.FlagTopCochains.
Definition orientation (D:Type):=Tr 0 (Circle<~>D).
Local Definition anchored `{Univalence}:orientation (loops spin_coeff) :=
 tr (Build_Equiv _ _ _ (PlaneMonodromy.circle_unit2 (psphere 1) (tr idpath)) oE equiv_S1_Circle^-1).
Definition path_orientation `{Univalence} (a b:spin_coeff):orientation (a=b).
Proof.
 refine (@conn_point_elim _ 0 spin_coeff spin_coeff_connected
  (fun a=>forall b,orientation (a=b)) _ _ a b).
 exact (@conn_point_elim _ 0 spin_coeff spin_coeff_connected (fun b=>orientation (point spin_coeff=b)) _ anchored).
Defined.
Definition direction_orientation `{Univalence}(T:R.base)(x:W.sphere T):orientation (axis_direction (W.reflection T) x).
Proof.
 pose (d:=S.degree T). pose (c:=S.charts T).
 pose (f:=(SpinAxis.anchor_eval (W.sphere T) d c x)^-1 (point spin_coeff)).
 pose (u:=SpinAxis.degree_equiv (W.sphere T) d c f).
 exact (Trunc_functor 0 (fun e=>(equiv_ap u (tr x) (tr (W.reflection T x)))^-1 oE e)
  (path_orientation (u (tr x)) (u (tr (W.reflection T x))))).
Defined.
Local Definition chart_in_component `{Univalence} {X:Type}(co:orientation X):
 merely {c:Circle<~>X & tr c=co}.
Proof. exact (@center _ (@isconnected_pred _ _ (conn_map_to_O (O:=Tr 0) _ co))). Defined.
Definition oriented_charts `{Univalence}:merely {c:G.region_charts F.presentation (fun T=>axis_direction (W.reflection T)) &
 forall i:G.regions F.presentation, tr (c i)=direction_orientation i.1 (pushr i.2)}.
Proof.
 pose (O:=fun i:G.regions F.presentation=>direction_orientation i.1 (pushr i.2)).
 pose (H':=fun i:G.regions F.presentation=>{c:Circle<~>axis_direction (W.reflection i.1) (pushr i.2) & tr c=O i}).
 pose proof (@center _ (@finite_sections_connected _ _ F.finite_chamber_orbits (-1) H'
  (fun i=>contr_inhabited_hprop _ (chart_in_component (O i))))) as p. strip_truncations.
 exact (tr ((fun i=>(p i).1);(fun i=>(p i).2))).
Defined.
End FrameOrientation.
