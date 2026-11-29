(** Empty regions have a contractible type of ordinary cochains. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.TerminalField.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.

Section EmptyRegion.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (U : C -> Type0)
    (absent : forall p, U p -> Empty) (X : Type0).

  Local Definition empty0 : Contr (cochain0 U X) := contr_unit.
  Local Ltac empty_step previous :=
    refine (@istrunc_sigma _ _ _ previous _); intro a;
    exact (vacant_fields _ (certificate inclusive U)
      (fun p r u => absent p (u p (ident p))) _).

  Definition empty1 : Contr (cochain1 proper inclusive weaken rank U X).
  Proof. empty_step empty0. Defined.

  Definition empty2 : Contr (cochain2 proper inclusive weaken rank U X).
  Proof. empty_step empty1. Defined.

  Definition empty3 : Contr (cochain3 proper inclusive weaken rank U X).
  Proof. empty_step empty2. Defined.

  Definition empty4 : Contr (cochain4 proper inclusive weaken rank U X).
  Proof. empty_step empty3. Defined.

  Definition empty5 : Contr (cochain5 proper inclusive weaken rank U X).
  Proof. empty_step empty4. Defined.

  Definition empty6 : Contr (cochain6 proper inclusive weaken rank U X).
  Proof. empty_step empty5. Defined.

  Definition empty7 : Contr (cochain7 proper inclusive weaken rank U X).
  Proof. empty_step empty6. Defined.

  Definition empty8 : Contr (cochain8 proper inclusive weaken rank U X).
  Proof. empty_step empty7. Defined.

  Definition empty9 : Contr (cochain9 proper inclusive weaken rank U X).
  Proof. empty_step empty8. Defined.

  Definition empty10 : Contr (cochain10 proper inclusive weaken rank U X).
  Proof. empty_step empty9. Defined.

  Definition empty11 : Contr (cochain11 proper inclusive weaken rank U X).
  Proof. empty_step empty10. Defined.

  Definition empty12 : Contr (cochain12 proper inclusive weaken rank U X).
  Proof. empty_step empty11. Defined.

  Definition empty13 : Contr (cochain13 proper inclusive weaken rank U X).
  Proof. empty_step empty12. Defined.

  Definition empty14 : Contr (cochain14 proper inclusive weaken rank U X).
  Proof. empty_step empty13. Defined.

  Definition empty15 : Contr (cochain15 proper inclusive weaken rank U X).
  Proof. empty_step empty14. Defined.

  Definition empty16 : Contr (cochain16 proper inclusive weaken rank U X).
  Proof. empty_step empty15. Defined.

  Definition empty17 : Contr (cochain17 proper inclusive weaken rank U X).
  Proof. empty_step empty16. Defined.
End EmptyRegion.

