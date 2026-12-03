{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayTensorWeight where

-- The May weight on every monomial of the actual countable Milnor
-- tensor polynomial ring. The finite cutoff is computed from the
-- monomial, and the proof below shows that every omitted multiplicity
-- is zero. Consequently no external degree bound is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Cubical.Data.FinData.Properties as FinP
open import Cubical.Data.Sigma using (_×_; discreteΣ)
open import Cubical.Relation.Nullary
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.MayMonomialWeight as MW
import HopfInvariantOne.Algebra.MayBinaryWeight as Binary
import HopfInvariantOne.Algebra.CubicFrobenius as CF

sumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
sumFin zero f = zero
sumFin (suc n) f = f fzero + sumFin n (λ s → f (fsuc s))

sumFin-cong : (n : ℕ) (f g : Fin n → ℕ)
  → ((s : Fin n) → f s ≡ g s) → sumFin n f ≡ sumFin n g
sumFin-cong zero f g eq = refl
sumFin-cong (suc n) f g eq = cong₂ _+_ (eq fzero)
  (sumFin-cong n (λ s → f (fsuc s)) (λ s → g (fsuc s)) (λ s → eq (fsuc s)))

sumFin-zero : (n : ℕ) (f : Fin n → ℕ)
  → ((s : Fin n) → f s ≡ 0) → sumFin n f ≡ 0
sumFin-zero zero f eq = refl
sumFin-zero (suc n) f eq = cong₂ _+_ (eq fzero)
  (sumFin-zero n (λ s → f (fsuc s)) (λ s → eq (fsuc s)))

sumFin-additive : (n : ℕ) (f g : Fin n → ℕ)
  → sumFin n (λ s → f s + g s) ≡ sumFin n f + sumFin n g
sumFin-additive zero f g = refl
sumFin-additive (suc n) f g = cong ((f fzero + g fzero) +_)
    (sumFin-additive n (λ s → f (fsuc s)) (λ s → g (fsuc s)))
  ∙ MW.sum-interchange (f fzero) (g fzero)
      (sumFin n (λ s → f (fsuc s))) (sumFin n (λ s → g (fsuc s)))

sumFin-monotone : (n : ℕ) (f g : Fin n → ℕ)
  → ((s : Fin n) → f s ≤ g s) → sumFin n f ≤ sumFin n g
sumFin-monotone zero f g le = ≤-refl
sumFin-monotone (suc n) f g le = ≤-+-≤ (le fzero)
  (sumFin-monotone n (λ s → f (fsuc s)) (λ s → g (fsuc s)) (λ s → le (fsuc s)))

sumFin-single : (n : ℕ) (target : Fin n) (c : ℕ) (f : Fin n → ℕ)
  → f target ≡ c → ((s : Fin n) → ¬ (s ≡ target) → f s ≡ 0)
  → sumFin n f ≡ c
sumFin-single (suc n) fzero c f at away = cong₂ _+_ at
    (sumFin-zero n (λ s → f (fsuc s)) (λ s → away (fsuc s) FinP.snotz))
  ∙ Nat.+-zero c
sumFin-single (suc n) (fsuc target) c f at away = cong₂ _+_
  (away fzero FinP.znots)
  (sumFin-single n target c (λ s → f (fsuc s)) at
    (λ s neq → away (fsuc s) (λ eq → neq (FinP.injSucFin eq))))

module Construction (arity : ℕ) where
  Variable : Type₀
  Variable = Fin arity × ℕ

  variable-discrete : Discrete Variable
  variable-discrete = discreteΣ FinP.discreteFin (λ _ → Nat.discreteℕ)

  generatorCost : ℕ → ℕ
  generatorCost j = suc (j + j)

  cost : Variable → ℕ
  cost v = generatorCost (v .snd)

  module M = MW.Construction Variable variable-discrete cost
  open M using (Monomial; multiplicity; contribution; power)

  -- Adding index+1 for each occurrence gives a (possibly generous)
  -- bound on every variable index that can occur in the monomial.
  supportBound : Monomial → ℕ
  supportBound = FCM.Rec.f Nat.isSetℕ (λ v → suc (v .snd)) 0 _+_
    Nat.+-comm Nat.+-zero (λ _ → refl) Nat.+-assoc

  outside-support : (m : Monomial) (v : Variable)
    → supportBound m ≤ v .snd → multiplicity v m ≡ 0
  outside-support = FCM.ElimProp.f
    (isPropΠ λ _ → isPropΠ λ _ → Nat.isSetℕ _ _)
    (λ w v le → M.indicator-other v w
      (λ eq → <-irrefl (subst (suc (w .snd) ≤_) (cong snd eq) le)))
    (λ v le → refl)
    (λ {x} {y} px py v le → cong₂ _+_
      (px v (≤-+-transʳ le)) (py v (≤-+-transˡ le)))

  slotWeight : ℕ → Monomial → ℕ
  slotWeight j m = sumFin arity (λ s → contribution (s , j) m)

  finiteWeight : ℕ → Monomial → ℕ
  finiteWeight zero m = zero
  finiteWeight (suc bound) m = slotWeight bound m + finiteWeight bound m

  weight : Monomial → ℕ
  weight m = finiteWeight (supportBound m) m

  slotWeight-outside : (m : Monomial) (j : ℕ)
    → supportBound m ≤ j → slotWeight j m ≡ 0
  slotWeight-outside m j le = sumFin-zero arity (λ s → contribution (s , j) m)
    (λ s → cong (λ z → generatorCost j · Binary.popcount z) (outside-support m (s , j) le)
      ∙ sym (Nat.0≡m·0 (generatorCost j)))

  finiteWeight-extension : (m : Monomial) (bound extra : ℕ)
    → supportBound m ≤ bound → finiteWeight (extra + bound) m ≡ finiteWeight bound m
  finiteWeight-extension m bound zero le = refl
  finiteWeight-extension m bound (suc extra) le = cong₂ _+_
    (slotWeight-outside m (extra + bound) (≤-trans le ≤SumRight))
    (finiteWeight-extension m bound extra le)

  weight-at-bound : (m : Monomial) (bound : ℕ)
    → supportBound m ≤ bound → finiteWeight bound m ≡ weight m
  weight-at-bound m bound (extra , eq) = cong (λ k → finiteWeight k m) (sym eq)
    ∙ finiteWeight-extension m (supportBound m) extra ≤-refl

  slotWeight-product : (j : ℕ) (m n : Monomial)
    → slotWeight j (m FCM.· n) ≤ slotWeight j m + slotWeight j n
  slotWeight-product j m n = subst (slotWeight j (m FCM.· n) ≤_)
    (sumFin-additive arity (λ s → contribution (s , j) m) (λ s → contribution (s , j) n))
    (sumFin-monotone arity (λ s → contribution (s , j) (m FCM.· n))
      (λ s → contribution (s , j) m + contribution (s , j) n)
      (λ s → M.contribution-product (s , j) m n))

  finiteWeight-product : (bound : ℕ) (m n : Monomial)
    → finiteWeight bound (m FCM.· n) ≤ finiteWeight bound m + finiteWeight bound n
  finiteWeight-product zero m n = ≤-refl
  finiteWeight-product (suc bound) m n = subst (finiteWeight (suc bound) (m FCM.· n) ≤_)
    (MW.sum-interchange (slotWeight bound m) (slotWeight bound n)
      (finiteWeight bound m) (finiteWeight bound n))
    (≤-+-≤ (slotWeight-product bound m n) (finiteWeight-product bound m n))

  weight-product : (m n : Monomial) → weight (m FCM.· n) ≤ weight m + weight n
  weight-product m n = subst (weight (m FCM.· n) ≤_)
    (cong₂ _+_ (weight-at-bound m (supportBound m + supportBound n) ≤SumLeft)
      (weight-at-bound n (supportBound m + supportBound n) ≤SumRight))
    (finiteWeight-product (supportBound m + supportBound n) m n)

  finiteWeight-square : (bound : ℕ) (m : Monomial)
    → finiteWeight bound (m FCM.· m) ≡ finiteWeight bound m
  finiteWeight-square zero m = refl
  finiteWeight-square (suc bound) m = cong₂ _+_
    (sumFin-cong arity (λ s → contribution (s , bound) (m FCM.· m))
      (λ s → contribution (s , bound) m) (λ s → M.contribution-square (s , bound) m))
    (finiteWeight-square bound m)

  weight-square : (m : Monomial) → weight (m FCM.· m) ≡ weight m
  weight-square m = finiteWeight-square (supportBound m + supportBound m) m
    ∙ weight-at-bound m (supportBound m + supportBound m) ≤SumLeft

  finiteWeight-power-two : (bound : ℕ) (m : Monomial) (k : ℕ)
    → finiteWeight bound (power m (CF.twoPower k)) ≡ finiteWeight bound m
  finiteWeight-power-two zero m k = refl
  finiteWeight-power-two (suc bound) m k = cong₂ _+_
    (sumFin-cong arity (λ s → contribution (s , bound) (power m (CF.twoPower k)))
      (λ s → contribution (s , bound) m) (λ s → M.contribution-power-two (s , bound) m k))
    (finiteWeight-power-two bound m k)

  weight-power-two : (m : Monomial) (k : ℕ)
    → weight (power m (CF.twoPower k)) ≡ weight m
  weight-power-two m k = sym (weight-at-bound (power m (CF.twoPower k)) common ≤SumLeft)
    ∙ finiteWeight-power-two common m k ∙ weight-at-bound m common ≤SumRight
    where common = supportBound (power m (CF.twoPower k)) + supportBound m

  weight-unit : weight FCM.ε ≡ 0
  weight-unit = refl

  contribution-distinct : (v w : Variable) → ¬ (v ≡ w)
    → contribution v FCM.⟦ w ⟧ ≡ 0
  contribution-distinct v w different = cong (λ z → cost v · Binary.popcount z)
    (M.indicator-other v w different) ∙ sym (Nat.0≡m·0 (cost v))

  slotWeight-generator : (s : Fin arity) (j : ℕ)
    → slotWeight j FCM.⟦ s , j ⟧ ≡ generatorCost j
  slotWeight-generator s j = sumFin-single arity s (generatorCost j)
    (λ t → contribution (t , j) FCM.⟦ s , j ⟧)
    (cong (λ z → generatorCost j · Binary.popcount z) (M.indicator-self (s , j))
      ∙ Nat.·-identityʳ (generatorCost j))
    (λ t different → contribution-distinct (t , j) (s , j)
      (λ equal → different (cong fst equal)))

  slotWeight-generator-other : (j : ℕ) (v : Variable) → ¬ (j ≡ v .snd)
    → slotWeight j FCM.⟦ v ⟧ ≡ 0
  slotWeight-generator-other j v different = sumFin-zero arity
    (λ s → contribution (s , j) FCM.⟦ v ⟧)
    (λ s → contribution-distinct (s , j) v (λ equal → different (cong snd equal)))

  finiteWeight-before-generator : (bound : ℕ) (v : Variable)
    → bound ≤ v .snd → finiteWeight bound FCM.⟦ v ⟧ ≡ 0
  finiteWeight-before-generator zero v le = refl
  finiteWeight-before-generator (suc bound) v le = cong₂ _+_
    (slotWeight-generator-other bound v
      (λ equal → <-irrefl (subst (suc bound ≤_) (sym equal) le)))
    (finiteWeight-before-generator bound v (≤-trans ≤-sucℕ le))

  weight-generator : (v : Variable) → weight FCM.⟦ v ⟧ ≡ cost v
  weight-generator (s , j) = cong₂ _+_ (slotWeight-generator s j)
    (finiteWeight-before-generator j (s , j) ≤-refl) ∙ Nat.+-zero (generatorCost j)

  weight-binary-generator : (v : Variable) (k : ℕ)
    → weight (power FCM.⟦ v ⟧ (CF.twoPower k)) ≡ cost v
  weight-binary-generator v k = weight-power-two FCM.⟦ v ⟧ k ∙ weight-generator v

  weight-square-lowers : (m : Monomial) → 1 ≤ weight m
    → weight (m FCM.· m) < weight m + weight m
  weight-square-lowers m positive = subst (λ w → suc w ≤ weight m + weight m)
    (sym (weight-square m)) (≤-+ʳ {k = weight m} positive)
