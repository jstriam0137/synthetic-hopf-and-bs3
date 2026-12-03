{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PositiveEMResolutionStage where

-- One geometric resolution step. Taking the fiber of evaluation at
-- every pointed positive-degree mod-two coordinate gives a projection
-- that kills ordinary cohomology in every positive degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ; coHomPointedElim)

module At (X : Pointed₀) where
  Coordinates = Σ[ n ∈ ℕ ] (X →∙ EM∙ ℤ/2 (suc n))
  product : Pointed₀
  product = ((c : Coordinates) → EM ℤ/2 (suc (c .fst))) , (λ c → 0ₖ (suc (c .fst)))
  evaluation : X →∙ product
  evaluation .fst x c = c .snd .fst x
  evaluation .snd i c = c .snd .snd i
  next = fiber∙ evaluation
  projection : next →∙ X
  projection = fst , refl

  kills : (n : ℕ) (x : coHom (suc n) ℤ/2 (typ X))
    → coHomFun (suc n) (projection .fst) x ≡ 0ₕ (suc n)
  kills n = coHomPointedElim {G = ℤ/2} n (pt X)
    (λ _ → ST.squash₂ _ _)
    (λ f based → cong ST.∣_∣₂ (funExt λ b → funExt⁻ (b .snd) (n , f , based)))
