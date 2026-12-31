{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IntegralWordCoordinate where

-- Every divided power is a coordinate with arbitrary coefficients.
-- The zero scalar makes the torsion hypothesis in WordColumns vacuous.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; isEvenT; isPropEvenOrOdd; evenOrOdd; module PlusBis)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHom; coHomK)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣; -ₕ^-gen)
open import CohomologyCoordinates using (Coordinates; transport-coordinates)
import WordColumns

module At (g : ℕ) (e : isEvenT (4 + g)) where
  private
    m = 4 + g
    abstract
      commute : {A : Type₀} (x y : coHom m A) → x ⌣ y ≡ y ⌣ x
      commute {A} x y = gradedComm-⌣ m m x y
        ∙ cong (λ z → -ₕ^-gen m m z (evenOrOdd m)
            (subst (λ j → coHom j A) (PlusBis.+'-comm m m) (y ⌣ x)))
            (isPropEvenOrOdd m (evenOrOdd m) (inl e))
        ∙ cong (λ q → subst (λ j → coHom j A) q (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm m m) refl)
        ∙ transportRefl _

  module C = WordColumns.At g commute
  open C.P using (degree; W; power)
  module With {U : Type₀} (encode : U ≃ W) (r : ℕ) where
    coordinate : U → coHomK (degree r)
    coordinate = power r ∘ fst encode

    abstract
      basis : (A : AbGroup ℓ-zero) → Coordinates (degree r) coordinate (EM∙ A (degree r))
      basis A = transport-coordinates encode _ (power r) (EM∙ A _)
        (C.WithCoefficients.coordinates 0 A (λ _ → refl) r)
