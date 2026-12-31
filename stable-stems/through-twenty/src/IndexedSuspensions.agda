{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IndexedSuspensions where

-- Comparing long suspension iterates by definitional equality can
-- expand the whole tower. Package the dimensions with the class
-- during induction, then recover the path in the fixed fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import SuspensionComposition using (S; raise; iterate)
open import StableStems.Range using (module Stem)

module Family (P : ℕ → ℕ → Type) (up : (a b : ℕ) → P a b → P (suc a) (suc b)) where
  private
    F : ℕ × ℕ → Type
    F (a , b) = P a b
  Total = Σ (ℕ × ℕ) F
  pack : (a b : ℕ) → P a b → Total
  pack a b x = (a , b) , x
  step : Total → Total
  step ((a , b) , x) = pack (suc a) (suc b) (up a b x)

  abstract
    unpack : (a b : ℕ) (x y : P a b) → pack a b x ≡ pack a b y → x ≡ y
    unpack a b x y e = subst (λ q → PathP (λ i → F (q i)) x y)
      (isSet× isSetℕ isSetℕ _ _ (cong fst e) refl) (λ i → snd (e i))

module Maps = Family (λ m d → S m →∙ S d) (λ m d → suspMap m)
module Classes = Family (λ m d → π' (suc m) (S d)) (λ m d → fst (suspMapπ'Hom m))

abstract
  combine : (m d k j : ℕ) (f : S m →∙ S d) →
    Maps.pack ((j + k) + m) ((j + k) + d) (raise m d (j + k) f) ≡
      Maps.pack (j + (k + m)) (j + (k + d)) (raise (k + m) (k + d) j (raise m d k f))
  combine m d k zero f = refl
  combine m d k (suc j) f = cong Maps.step (combine m d k j f)

  through : (s k j : ℕ) (x : fst (Stem.G s 0)) →
    Classes.pack (Stem.index s (j + k)) (suc ((j + k) + s))
      (fst (fst (Stem.stabilize s (j + k))) x) ≡
    Classes.pack (j + Stem.index s k) (j + suc (k + s))
      (fst (iterate (Stem.index s k) (suc (k + s)) j) (fst (fst (Stem.stabilize s k)) x))
  through s k zero x = refl
  through s k (suc j) x = cong Classes.step (through s k j x)
