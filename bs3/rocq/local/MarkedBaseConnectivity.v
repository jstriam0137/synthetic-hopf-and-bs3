Require OctahedralAction RotationTorsors.
From HoTT Require Import Basics Types Pointed Truncations.
Require Import TorsorCoordinates.
Require OctahedralOrbits.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedBaseConnectivity.
Module M:=OctahedralOrbits.OctahedralOrbits.
Module R:=RotationTorsors.RotationTorsors.
Local Opaque M.transporter M.act R.act_axis.
Definition both (T:R.base) := (R.axes T * M.diagonals T)%type.
Section Geometry.
Context `{Univalence}.
Local Definition i0 := R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Local Definition d0 := M.diagonals_at_origin^-1 M.main_diagonal.
Definition flag0 : sig both := (R.origin;(i0,d0)).
Local Definition move (i:R.axes R.origin)(d:M.diagonals R.origin) :
  flag0 = (R.origin;(i,d)).
Proof.
  pose (r:=M.transporter (R.axes_at_origin i) (M.diagonals_at_origin d)).
  pose (p:=torsor_turn R.rotation_group r).
  pose (h:=M.transporter_spec (R.axes_at_origin i) (M.diagonals_at_origin d)).
  refine (path_sigma both flag0 (R.origin;(i,d)) p _).
  refine (transport_prod (P:=R.axes) (Q:=M.diagonals) p (i0,d0) @ _). apply path_prod.
  - apply (equiv_inj R.axes_at_origin).
    exact (turn_on_coordinates R.rotation_group R.act_axis r i0 @
      ap (R.act_axis r) (eisretr R.axes_at_origin OctahedralAction.OctahedralAction.z_axis) @ ap fst h).
  - apply (equiv_inj M.diagonals_at_origin).
    transitivity (M.act r (M.diagonals_at_origin d0)).
    + exact (turn_on_coordinates R.rotation_group M.act r d0).
    + transitivity (M.act r M.main_diagonal).
      * exact (ap (M.act r) (eisretr M.diagonals_at_origin M.main_diagonal)).
      * exact (ap snd h).
Defined.
Definition flag_base_connected : IsConnected (Tr 0) (sig both).
Proof.
  apply isconnected_from_elim. intros Z hz f. exists (f flag0).
  intros [[t q] [i d]]. revert i d. strip_truncations. destruct q.
  intros i d. exact (ap f (move i d)^).
Defined.
Definition axis_base_connected : IsConnected (Tr 0) (sig R.axes).
Proof.
  apply isconnected_from_elim. intros Z hz f. exists (f (R.origin;i0)).
  intros [[t q] i]. revert i. strip_truncations. destruct q. intro i.
  exact (ap (fun z:sig both=>f (z.1;fst z.2)) (move i d0)^).
Defined.
Definition diagonal_base_connected : IsConnected (Tr 0) (sig M.diagonals).
Proof.
  apply isconnected_from_elim. intros Z hz f. exists (f (R.origin;d0)).
  intros [[t q] d]. revert d. strip_truncations. destruct q. intro d.
  exact (ap (fun z:sig both=>f (z.1;snd z.2)) (move i0 d)^).
Defined.
End Geometry.
End MarkedBaseConnectivity.
