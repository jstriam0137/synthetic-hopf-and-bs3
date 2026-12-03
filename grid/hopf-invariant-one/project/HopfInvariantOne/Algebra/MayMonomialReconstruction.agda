{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayMonomialReconstruction where

-- Every actual tensor monomial is reconstructed from all of its
-- finitely many generator multiplicities. Equality is proved using
-- count extensionality, not a chosen syntactic representative.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order hiding (eq; lt; gt)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MonomialMultiplicity as Multiplicity

module Construction (arity : ℕ) where
  module W = Weight.Construction arity
  open W using (Variable; supportBound)
  open W.M using (Monomial; multiplicity; power)
  module Ext = Multiplicity.Construction Variable W.variable-discrete

  productFin : (n : ℕ) → (Fin n → Monomial) → Monomial
  productFin zero f = FCM.ε
  productFin (suc n) f = f fzero FCM.· productFin n (λ s → f (fsuc s))

  multiplicity-productFin : (v : Variable) (n : ℕ) (f : Fin n → Monomial)
    → multiplicity v (productFin n f) ≡ Weight.sumFin n (λ s → multiplicity v (f s))
  multiplicity-productFin v zero f = refl
  multiplicity-productFin v (suc n) f = cong (multiplicity v (f fzero) +_)
    (multiplicity-productFin v n (λ s → f (fsuc s)))

  levelProduct : ℕ → Monomial → Monomial
  levelProduct j m = productFin arity (λ s → power FCM.⟦ s , j ⟧ (multiplicity (s , j) m))

  levelProduct-self : (s : Fin arity) (j : ℕ) (m : Monomial)
    → multiplicity (s , j) (levelProduct j m) ≡ multiplicity (s , j) m
  levelProduct-self s j m = multiplicity-productFin (s , j) arity
      (λ t → power FCM.⟦ t , j ⟧ (multiplicity (t , j) m))
    ∙ Weight.sumFin-single arity s (multiplicity (s , j) m)
      (λ t → multiplicity (s , j) (power FCM.⟦ t , j ⟧ (multiplicity (t , j) m)))
      (W.M.generator-power-self (s , j) (multiplicity (s , j) m))
      (λ t different → W.M.generator-power-other (s , j) (t , j)
        (λ equal → different (sym (cong fst equal))) (multiplicity (t , j) m))

  levelProduct-same-index : (v : Variable) (j : ℕ) (m : Monomial) → v .snd ≡ j
    → multiplicity v (levelProduct j m) ≡ multiplicity v m
  levelProduct-same-index (s , k) j m equal =
    cong (λ z → multiplicity (s , z) (levelProduct j m)) equal
    ∙ levelProduct-self s j m ∙ cong (λ z → multiplicity (s , z) m) (sym equal)

  levelProduct-other : (v : Variable) (j : ℕ) (m : Monomial) → ¬ (v .snd ≡ j)
    → multiplicity v (levelProduct j m) ≡ 0
  levelProduct-other v j m different = multiplicity-productFin v arity
      (λ t → power FCM.⟦ t , j ⟧ (multiplicity (t , j) m))
    ∙ Weight.sumFin-zero arity
      (λ t → multiplicity v (power FCM.⟦ t , j ⟧ (multiplicity (t , j) m)))
      (λ t → W.M.generator-power-other v (t , j)
        (λ equal → different (cong snd equal)) (multiplicity (t , j) m))

  reconstruct : ℕ → Monomial → Monomial
  reconstruct zero m = FCM.ε
  reconstruct (suc bound) m = levelProduct bound m FCM.· reconstruct bound m

  count-above : (bound : ℕ) (m : Monomial) (v : Variable) → bound ≤ v .snd
    → multiplicity v (reconstruct bound m) ≡ 0
  count-above zero m v le = refl
  count-above (suc bound) m v le = cong₂ _+_
    (levelProduct-other v bound m
      (λ equal → <-irrefl (subst (suc bound ≤_) equal le)))
    (count-above bound m v (≤-trans ≤-sucℕ le))

  count-below : (bound : ℕ) (m : Monomial) (v : Variable) → v .snd < bound
    → multiplicity v (reconstruct bound m) ≡ multiplicity v m
  count-below zero m v lt = Empty.rec (¬-<-zero lt)
  count-below (suc bound) m v lt with <-split lt
  ... | inl smaller = cong₂ _+_ (levelProduct-other v bound m (<→≢ smaller))
    (count-below bound m v smaller)
  ... | inr equal = cong₂ _+_ (levelProduct-same-index v bound m equal)
    (count-above bound m v (≤-reflexive (sym equal))) ∙ Nat.+-zero (multiplicity v m)

  reconstruct-at-bound : (m : Monomial) (bound : ℕ) → supportBound m ≤ bound
    → reconstruct bound m ≡ m
  reconstruct-at-bound m bound support = Ext.multiplicity-extensional (reconstruct bound m) m counts
    where
    counts : (v : Variable) → multiplicity v (reconstruct bound m) ≡ multiplicity v m
    counts v with splitℕ-< (v .snd) bound
    ... | inl below = count-below bound m v below
    ... | inr above = count-above bound m v above
      ∙ sym (W.outside-support m v (≤-trans support above))

  reconstruct-monomial : (m : Monomial) → reconstruct (supportBound m) m ≡ m
  reconstruct-monomial m = reconstruct-at-bound m (supportBound m) ≤-refl
