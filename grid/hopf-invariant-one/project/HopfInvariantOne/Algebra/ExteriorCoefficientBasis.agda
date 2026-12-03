{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorCoefficientBasis where

-- Additive maps out of the actual finite exterior ring, and out of
-- free modules over it, are determined by their squarefree F₂ basis
-- values. This follows from the proved basis equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.FreeModule as FM

module Construction (n : ℕ) where
  private module S = Selection.Construction (B.Mask n) (λ _ → AC.Scalars)

  agreement : ∀ {ℓ} (H : AbGroup ℓ) (f g : AbGroupHom (E.Coefficient n) H)
    → ((m : B.Mask n) → f .fst (B.monomial n m) ≡ g .fst (B.monomial n m))
    → (r : E.Coefficient n .fst) → f .fst r ≡ g .fst r
  agreement H f g same r = cong (f .fst) (sym (B.decode-encode n r))
    ∙ S.hom-agreement H (compGroupHom (B.At.decode n) f) (compGroupHom (B.At.decode n) g)
      coefficient (B.encode n .fst r)
    ∙ cong (g .fst) (B.decode-encode n r)
    where
    coefficient : (m : B.Mask n) (b : Bool)
      → f .fst (B.basis n m .fst b) ≡ g .fst (B.basis n m .fst b)
    coefficient m false = IsGroupHom.pres1 (compGroupHom (B.basis n m) f .snd)
      ∙ sym (IsGroupHom.pres1 (compGroupHom (B.basis n m) g .snd))
    coefficient m true = same m

  module Free (I : Type₀) where
    private
      R = CommRing→Ring (E.Ring n)
      module F = FM.Construction R I
      module T = Selection.Construction I (λ _ → E.Coefficient n)

    hom-agreement : ∀ {ℓ} (H : AbGroup ℓ) (f g : AbGroupHom F.Group H)
      → ((i : I) (m : B.Mask n)
        → f .fst (F.inclusion i .fst (B.monomial n m))
          ≡ g .fst (F.inclusion i .fst (B.monomial n m)))
      → (x : F.Group .fst) → f .fst x ≡ g .fst x
    hom-agreement H f g same = T.hom-agreement H f g
      (λ i → agreement H (compGroupHom (F.inclusion i) f) (compGroupHom (F.inclusion i) g) (same i))
