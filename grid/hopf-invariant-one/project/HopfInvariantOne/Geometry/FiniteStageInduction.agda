{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteStageInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; zero-≤; suc-≤-suc)
open import Cubical.Data.FinSet.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.FiniteCofiberStage as Positive
import HopfInvariantOne.Geometry.FiniteCofiberDegreeZero as Zero

module At (X : ℕ → Pointed₀) (i : (j : ℕ) → X j →∙ X (suc j)) (G : AbGroup ℓ-zero) (D : ℕ)
  (initial : ∀ d → d ≤ D → isFinSet (coHomRed d G (X 0)))
  (layer : ∀ j d → d ≤ suc D → isFinSet (coHomRed d G (cofib∙ (i j .fst)))) where

  finite : (j d : ℕ) → d ≤ D → isFinSet (coHomRed d G (X j))
  finite zero d p = initial d p
  finite (suc j) zero p = Zero.At.finite-stage (i j) G
    (layer j 0 zero-≤) (finite j 0 p) (layer j 1 (suc-≤-suc p))
  finite (suc j) (suc n) p = Positive.At.finite-stage (i j) G n
    (finite j n (≤-trans ≤-sucℕ p))
    (layer j (suc n) (≤-trans p ≤-sucℕ))
    (finite j (suc n) p)
    (layer j (suc (suc n)) (suc-≤-suc p))
