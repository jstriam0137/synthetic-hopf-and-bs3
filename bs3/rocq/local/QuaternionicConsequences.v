From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Cofiber.
From HoTT.Spaces Require Import Spheres.
Require SyntheticS3Delooping QuaternionicGeometry.
Local Open Scope pointed_scope.

Module QuaternionicConsequences.
Module D := SyntheticS3Delooping.SyntheticS3Delooping.
Module G := QuaternionicGeometry.QuaternionicGeometry.
Local Opaque D.BS3 D.BS3_connected D.loop_BS3.

(** Multiplication and its higher associativity laws. *)
Definition multiply := @G.multiply D.BS3 D.loop_BS3.
Definition laws := @G.laws D.BS3 D.loop_BS3.
Definition associator := @G.associator D.BS3 D.loop_BS3.
Definition pentagonator := @G.pentagonator D.BS3 D.loop_BS3.
Definition triangulator := @G.triangulator D.BS3 D.loop_BS3.
Definition associahedron_five := @G.associahedron_five D.BS3 D.loop_BS3.
Definition higher := @G.higher D.BS3 D.loop_BS3.
Definition normalized_fillers := @G.normalized_fillers D.BS3.
Definition rebracketing := @G.rebracketing D.BS3 D.loop_BS3.
Definition higher_rebracketing := @G.higher_rebracketing D.BS3.

(** The projective tower and its tautological bundles. *)
Definition HP := @G.HP D.BS3.
Definition inclusion := @G.inclusion D.BS3.
Definition tautological := @G.tautological D.BS3.
Definition free_transitive := @G.free_transitive D.BS3.
Definition sphere_total := @G.sphere_total D.BS3 D.loop_BS3.
Definition trivialize := @G.trivialize D.BS3 D.loop_BS3.
Definition sphere_fibers := @G.sphere_fibers D.BS3 D.loop_BS3 D.BS3_connected.
Definition successor := @G.successor D.BS3.
Definition HP0 := @G.HP0 D.BS3.
Definition HP1 := @G.HP1 D.BS3 D.loop_BS3.
Definition quaternionic_hopf := @G.quaternionic_hopf D.BS3 D.loop_BS3.
Definition HP2 := @G.HP2 D.BS3 D.loop_BS3.
Definition HP_infinity := @G.HP_infinity D.BS3.
Definition HP_infinity_equiv : HP_infinity <~>* D.BS3 :=
  @G.HP_infinity_equiv D.BS3 D.BS3_connected.

(** The quaternionic Hopf family extends over the plane. *)
Definition attaching_cofiber_equiv := @G.attaching_cofiber_equiv D.BS3 D.loop_BS3.
Definition bundle_extends := @G.bundle_extends D.BS3 D.loop_BS3.
Definition plane_associator := @G.plane_associator D.BS3 D.loop_BS3.
Definition hopf_from_loop_associator := @G.hopf_from_loop_associator D.BS3 D.loop_BS3.
Definition fiber_from_loop_associator := @G.fiber_from_loop_associator D.BS3 D.loop_BS3.

(** The octonionic Hopf construction using the plane-derived associator. *)
Definition octonionic_family := @G.octonionic_family D.BS3 D.loop_BS3.
Definition octonionic_total : psigma octonionic_family <~>* psphere 15 :=
  @G.octonionic_total D.BS3 D.loop_BS3.
Definition octonionic_projection : psphere 15 ->* psphere 8 :=
  @G.octonionic_projection D.BS3 D.loop_BS3.
Definition octonionic_fiber : pfiber octonionic_projection <~>* psphere 7 :=
  @G.octonionic_fiber D.BS3 D.loop_BS3.
Definition octonionic_fibers := @G.octonionic_fibers D.BS3 D.loop_BS3.
Definition octonionic_inclusion := @G.octonionic_inclusion D.BS3 D.loop_BS3.

(** The cofiber of the octonionic Hopf projection and its projective line. *)
Definition cayley_plane := @G.cayley_plane D.BS3 D.loop_BS3.
Definition cayley_line := @G.cayley_line D.BS3 D.loop_BS3.
Definition cayley_quotient :
  [Cofiber cayley_line, cf_apex cayley_line] <~>* psphere 16 :=
  @G.cayley_quotient D.BS3 D.loop_BS3.
End QuaternionicConsequences.
