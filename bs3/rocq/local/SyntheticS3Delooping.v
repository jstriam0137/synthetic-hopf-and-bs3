From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Spheres.
From HoTT.Axioms Require Import Univalence.
Require FlagwiseDelooping.
Require IntegralFlagAgreement.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module SyntheticS3Delooping.
Local Definition glued :
  @FlagwiseDelooping.FlagwiseDelooping.comparison univalence_axiom :=
  @IntegralFlagAgreement.IntegralFlagAgreement.agreement univalence_axiom.

(** The complex Hopf fibration identifies the 2-connected cover of the
    real projective plane with the synthetic 3-sphere. The coordinate-axis
    and body-diagonal charts identify these fibers on the common flags of
    the octahedral action. Gluing their families gives a fibration whose
    total space is equivalent to the orbit pushout. Simple connectivity and
    the cohomology calculation with abelian coefficients show that this
    pushout is contractible. The fiber is then the pointed loop space of
    the base. *)
Definition construction :
  {B : pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)} :=
  @FlagwiseDelooping.FlagwiseDelooping.delooping univalence_axiom glued.

Definition BS3 : pType := construction.1.
Definition BS3_connected : IsConnected (Tr 0) BS3 := fst construction.2.
Definition loop_BS3 : loops BS3 <~>* psphere 3 := snd construction.2.
End SyntheticS3Delooping.
