{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MonomialEquality where

-- Decidable equality of finite commutative monomials follows from
-- decidable equality of variables. The multiset decision procedure
-- removes one occurrence at a time; it requires no order or choice.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (compEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; discreteℕ; suc-predℕ; snotz; znots)
open import Cubical.Relation.Nullary
import Cubical.HITs.FiniteMultiset as FM
import Cubical.HITs.AssocList.Properties as AL
import Cubical.HITs.FreeComMonoids as FCM

module MultisetDecision {ℓ} {A : Type ℓ} (discreteA : Discrete A) where
  open FM using (FMSet; []; _∷_; trunc)
  private
    count = FM.FMScount discreteA
    remove = FM.remove1 discreteA

  cons-injective : (a : A) {xs ys : FMSet A} → a ∷ xs ≡ a ∷ ys → xs ≡ ys
  cons-injective a {xs} {ys} p = FM.remove1-≡-lemma discreteA xs refl
    ∙ cong (remove a) p ∙ sym (FM.remove1-≡-lemma discreteA ys refl)

  empty-decision : (xs : FMSet A) → Dec ([] ≡ xs)
  empty-decision = FM.ElimProp.f (isPropDec (trunc _ _)) (yes refl)
    (λ x {xs} _ → no λ p → znots
      (cong (count x) p ∙ FM.FMScount-≡-lemma-refl discreteA xs))

  private
    step : (a : A) {xs : FMSet A}
      → ((ys : FMSet A) → Dec (xs ≡ ys))
      → (ys : FMSet A) → Dec (a ∷ xs ≡ ys)
    step a {xs} decide ys with discreteℕ (count a ys) 0
    ... | yes zero-count = no λ p → snotz
      (sym (FM.FMScount-≡-lemma-refl discreteA xs) ∙ cong (count a) p ∙ zero-count)
    ... | no nonzero with decide (remove a ys)
    ... | yes p = yes (cong (a ∷_) p ∙ sym (FM.remove1-suc-lemma discreteA a
      (predℕ (count a ys)) ys (suc-predℕ (count a ys) nonzero)))
    ... | no unequal = no λ p → unequal (cons-injective a
      (p ∙ FM.remove1-suc-lemma discreteA a (predℕ (count a ys)) ys
        (suc-predℕ (count a ys) nonzero)))

  discrete : Discrete (FMSet A)
  discrete = FM.ElimProp.f (isPropΠ λ _ → isPropDec (trunc _ _)) empty-decision step

discreteMonomial : ∀ {ℓ} {A : Type ℓ} → Discrete A → Discrete (FCM.FreeComMonoid A)
discreteMonomial discreteA = EquivPresDiscrete
  (compEquiv AL.FMSet≃AssocList FCM.AssocList≃FreeComMonoid)
  (MultisetDecision.discrete discreteA)
