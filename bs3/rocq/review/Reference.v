(** External client for the delooping and the resulting Hopf family. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres.
Require SyntheticS3Delooping QuaternionicConsequences.
Local Open Scope pointed_scope.
Module D := SyntheticS3Delooping.SyntheticS3Delooping.
Module Q := QuaternionicConsequences.QuaternionicConsequences.
Definition delooping : pType := D.BS3.
Definition connected : IsConnected (Tr 0) delooping := D.BS3_connected.
Definition loop_equiv : loops delooping <~>* psphere 3 := D.loop_BS3.
Definition hopf_projection : psphere 15 ->* psphere 8 := Q.octonionic_projection.
Definition hopf_fibre : pfiber hopf_projection <~>* psphere 7 := Q.octonionic_fiber.
Definition plane_quotient := Q.cayley_quotient.
Check @delooping.
Check @connected.
Check @loop_equiv.
Check @hopf_projection.
Check @hopf_fibre.
Check @plane_quotient.
Print Assumptions delooping.
Print Assumptions connected.
Print Assumptions loop_equiv.
Print Assumptions hopf_projection.
Print Assumptions hopf_fibre.
Print Assumptions plane_quotient.
