{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.EquivalenceInductionComputation where

-- Propositional computation for ordinary equivalence induction. This
-- uses the contractible total space of equivalences, not equality
-- reflection or a judgmental computation rule for univalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (EquivJ; EquivContr; contrSinglEquiv)

private
  variable ℓ ℓP : Level

equivJRefl : {B : Type ℓ}
  (P : (A : Type ℓ) → A ≃ B → Type ℓP)
  (base : P B (idEquiv B)) → EquivJ P base (idEquiv B) ≡ base
equivJRefl {B = B} P base =
  cong (λ p → subst (λ z → P (fst z) (snd z)) p base)
    (isProp→isSet (isContr→isProp (EquivContr B))
      (B , idEquiv B) (B , idEquiv B) (contrSinglEquiv (idEquiv B)) refl)
  ∙ transportRefl base
