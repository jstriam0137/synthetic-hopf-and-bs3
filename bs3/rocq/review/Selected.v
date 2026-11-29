(** External client of the selected sweep for the Cayley--Dickson multiplication. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres.
Require CDSelectedNullhomotopy CDSelectedOctonionicHopf.
Local Open Scope pointed_scope.
Module N := CDSelectedNullhomotopy.CDSelectedNullhomotopy.
Module O := CDSelectedOctonionicHopf.CDSelectedOctonionicHopf.
Definition nullhomotopy := N.attaching_nullhomotopy.
Definition multiplication_agrees := N.multiplication_agrees.
Definition associator := O.associator.
Definition hopf_projection : psphere 15 ->* psphere 8 := O.projection.
Definition hopf_fibre : pfiber hopf_projection <~>* psphere 7 := O.fiber.
Check @nullhomotopy.
Check @multiplication_agrees.
Check @associator.
Check @hopf_projection.
Check @hopf_fibre.
Print Assumptions nullhomotopy.
Print Assumptions multiplication_agrees.
Print Assumptions associator.
Print Assumptions hopf_projection.
Print Assumptions hopf_fibre.
