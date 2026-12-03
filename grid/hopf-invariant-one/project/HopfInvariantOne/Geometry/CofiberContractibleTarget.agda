{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberContractibleTarget where

-- If the codomain of an arrow is contractible, its ACTUAL connecting
-- map is an equivalence with suspension. This identifies the specific
-- map, not only the equivalence type of the two spaces.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit*; tt; tt*)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as Change

private variable ℓ : Level

suspension-id : (A : Type ℓ) → suspFun∙ (idfun A) ≡ idfun∙ (Susp∙ A)
suspension-id A = ΣPathP
  ((funExt λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

module Terminal (A : Type ℓ) where
  arrow : A → Unit* {ℓ}
  arrow _ = tt*

  backward : Susp A → cofib arrow
  backward north = inl tt
  backward south = inr tt*
  backward (merid a i) = push a i

  forward-backward : (x : Susp A) → Cof.connecting arrow (backward x) ≡ x
  forward-backward north = refl
  forward-backward south = refl
  forward-backward (merid a i) = refl

  backward-forward : (x : cofib arrow) → backward (Cof.connecting arrow x) ≡ x
  backward-forward (inl tt) = refl
  backward-forward (inr tt*) = refl
  backward-forward (push a i) = refl

  equivalence : cofib∙ arrow ≃∙ Susp∙ A
  equivalence = isoToEquiv
    (iso (Cof.connecting arrow) backward forward-backward backward-forward) , refl

module Construction {A B : Type ℓ} (f : A → B) (contractible : isContr B) where
  private
    target-equivalence : B ≃ Unit* {ℓ}
    target-equivalence = isoToEquiv
      (iso (λ _ → tt*) (λ _ → contractible .fst)
        (λ { tt* → refl }) (contractible .snd))
    module C = Change.Construction f (Terminal.arrow A)
      (idEquiv A) target-equivalence (λ _ → refl)

    composite : cofib∙ f ≃∙ Susp∙ A
    composite = compEquiv∙ C.cofiberEquiv (Terminal.equivalence A)

    agrees : ≃∙map composite ≡ Cof.connecting∙ f
    agrees = Cof.connecting-natural∙ f (Terminal.arrow A)
      (idfun A) (λ _ → tt*) (λ _ → refl)
      ∙ cong (_∘∙ Cof.connecting∙ f) (suspension-id A)
      ∙ ∘∙-idʳ (Cof.connecting∙ f)

  connecting-is-equivalence : isEquiv (Cof.connecting f)
  connecting-is-equivalence = subst isEquiv (cong fst agrees) (composite .fst .snd)

  equivalence : cofib∙ f ≃∙ Susp∙ A
  equivalence = (Cof.connecting f , connecting-is-equivalence) , refl
