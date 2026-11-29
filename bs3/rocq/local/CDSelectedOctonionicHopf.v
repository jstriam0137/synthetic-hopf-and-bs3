(** The associator and octonionic Hopf fibration for the original
    Cayley--Dickson multiplication on the quaternionic sphere. *)
From HoTT Require Import Basics Types Pointed.
From HoTT.Axioms Require Import Univalence.
Require CDSelectedNullhomotopy CDHopfFromAgreement.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module CDSelectedOctonionicHopf.
Local Notation e:=SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3^-1*.
Definition product:CDHopfFromAgreement.CDHopfFromAgreement.preserves_product e:=
  fun a x=>ap e (CDSelectedNullhomotopy.CDSelectedNullhomotopy.multiplication_agrees a x) @
    DeloopedCoherence.DeloopedCoherence.preserves e a x.
Definition octonionic_hopf:CDHopfFromAgreement.CDHopfFromAgreement.package e:=
  CDHopfFromAgreement.CDHopfFromAgreement.from_comparison e product.
Definition associator:=octonionic_hopf.2.1.
Definition projection:=octonionic_hopf.2.2.1.
Definition fiber:=snd octonionic_hopf.2.2.2.
End CDSelectedOctonionicHopf.
