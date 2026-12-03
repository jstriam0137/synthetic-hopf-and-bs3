{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MonomialMultiplicity where

-- Extensionality of actual commutative monomials by generator
-- multiplicities, obtained from the pinned finite-multiset theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; _+_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Relation.Nullary
import Cubical.HITs.FreeComMonoids as FCM
import Cubical.HITs.FiniteMultiset as FM
import Cubical.HITs.FiniteMultiset.CountExtensionality as FMExt
import Cubical.HITs.AssocList.Properties as AL
import HopfInvariantOne.Algebra.MayMonomialWeight as MW

module Construction (I : Type₀) (discreteI : Discrete I) where
  module M = MW.Construction I discreteI (λ _ → 0)
  open M public using (Monomial; multiplicity; indicator)

  multiset-presentation : FM.FMSet I ≃ Monomial
  multiset-presentation = compEquiv AL.FMSet≃AssocList FCM.AssocList≃FreeComMonoid

  fromMultiset : FM.FMSet I → Monomial
  fromMultiset = multiset-presentation .fst

  toMultiset : Monomial → FM.FMSet I
  toMultiset = invEq multiset-presentation

  indicator-step : (v w : I) (n : ℕ)
    → indicator v w + n ≡ FM.FMScount-∷* discreteI v w n
  indicator-step v w n with discreteI v w
  ... | yes _ = refl
  ... | no _ = refl

  count-fromMultiset : (v : I) (xs : FM.FMSet I)
    → multiplicity v (fromMultiset xs) ≡ FM.FMScount discreteI v xs
  count-fromMultiset v = FM.ElimProp.f (Nat.isSetℕ _ _) refl
    (λ w {xs} ih → cong (_+ multiplicity v (fromMultiset xs)) (Nat.+-zero (indicator v w))
      ∙ cong (indicator v w +_) ih ∙ indicator-step v w (FM.FMScount discreteI v xs))

  count-toMultiset : (v : I) (m : Monomial)
    → FM.FMScount discreteI v (toMultiset m) ≡ multiplicity v m
  count-toMultiset v m = sym (count-fromMultiset v (toMultiset m))
    ∙ cong (multiplicity v) (secEq multiset-presentation m)

  multiplicity-extensional : (m n : Monomial)
    → ((v : I) → multiplicity v m ≡ multiplicity v n) → m ≡ n
  multiplicity-extensional m n equal = sym (secEq multiset-presentation m)
    ∙ cong fromMultiset (FMExt.FMScountExt.Thm discreteI (toMultiset m) (toMultiset n)
      (λ v → count-toMultiset v m ∙ equal v ∙ sym (count-toMultiset v n)))
    ∙ secEq multiset-presentation n
