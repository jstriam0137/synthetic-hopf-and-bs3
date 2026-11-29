(** Ordinary lower-closed membership certificates.  This connects a
    decidable hProp region to the existing relevant cochain backend. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section Certificates.
  Context `{Funext} {Cell : Type} (inclusive : Cell -> Cell -> Type).
  Context (U : Cell -> Type) {propU : forall q, IsHProp (U q)}.
  Local Existing Instance propU.

  Global Instance certificate_hprop (p : Cell)
    : IsHProp (certificate inclusive U p) := _.

  Context (ident : forall p, inclusive p p)
    (closed : forall q p, inclusive q p -> U p -> U q).

  Definition certificate_evaluation (p : Cell)
    : certificate inclusive U p <~> U p
    := equiv_iff_hprop (fun u => u p (ident p))
         (fun u q h => closed q p h u).

  Definition certificate_decision (p : Cell) (decide : Decidable (U p))
    : Decidable (certificate inclusive U p).
  Proof.
    destruct decide as [u|no].
    - left. exact (fun q h => closed q p h u).
    - right. exact (fun c => no (c p (ident p))).
  Defined.
End Certificates.

