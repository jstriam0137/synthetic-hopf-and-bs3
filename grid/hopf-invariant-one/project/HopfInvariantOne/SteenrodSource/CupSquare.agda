{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CupSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.Order2
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CoefficientTrivialization

open PlusBis




⌣ₖ₂ : {n m : ℕ} → EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n +' m)
⌣ₖ₂ = _⌣ₖ_ {G'' = ℤ/2Ring}

-- On equal degrees the graded-commutativity transport has equal endpoints,
-- so setness of the natural numbers removes it.
cup-comm-equal : (n : ℕ) (x y : EM ℤ/2 n) → ⌣ₖ₂ x y ≡ ⌣ₖ₂ y x
cup-comm-equal n x y =
  ⌣ₖ-commℤ/2 n n x y
  ∙ cong (λ p → subst (EM ℤ/2) p (⌣ₖ₂ y x))
      (isSetℕ _ _ (+'-comm n n) refl)
  ∙ transportRefl (⌣ₖ₂ y x)

private
  cancel-cross : (k : ℕ) (a b d : EM ℤ/2 k)
    → (a +ₖ b) +ₖ (b +ₖ d) ≡ a +ₖ d
  cancel-cross k a b d =
    sym (assocₖ k a b (b +ₖ d))
    ∙ cong (a +ₖ_) (assocₖ k b b d)
    ∙ cong (λ z → a +ₖ (z +ₖ d)) (+ₖ≡id-ℤ/2 k b)
    ∙ cong (a +ₖ_) (lUnitₖ k d)

cup-square-additive : (n : ℕ) (x y : EM ℤ/2 n)
  → ⌣ₖ₂ (x +ₖ y) (x +ₖ y) ≡ ⌣ₖ₂ x x +ₖ ⌣ₖ₂ y y
cup-square-additive n x y =
  distrR⌣ₖ {G'' = ℤ/2Ring} n n x y (x +ₖ y)
  ∙ cong₂ _+ₖ_ (distrL⌣ₖ {G'' = ℤ/2Ring} n n x x y) (distrL⌣ₖ {G'' = ℤ/2Ring} n n y x y)
  ∙ cong (λ z → (⌣ₖ₂ x x +ₖ ⌣ₖ₂ x y) +ₖ (z +ₖ ⌣ₖ₂ y y))
      (cup-comm-equal n y x)
  ∙ cancel-cross (n +' n) (⌣ₖ₂ x x) (⌣ₖ₂ x y) (⌣ₖ₂ y y)

