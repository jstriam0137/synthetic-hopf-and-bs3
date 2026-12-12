{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SecondPower where

-- The second application of P¹ has mod-three input and output.
-- The low-dimensional Adem identity below remains a separate goal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import StemSeven.JamesModThree using (module Nine; module Twelve)
open import StemSeven.ReducedPower using (ThreeLaw; eight; additive₃)
open import StemSeven.JamesThirdCell using (Nonzero)
open import StemSeven.TwelfthCoefficient using (comparison)
import StemSeven.HigherPower as H
import StemSeven.PowerFibre as F
import StemSeven.PointedPowerTest as P
import StemSeven.ReducedPowerTest as R

module On (h : ThreeLaw) where
  ψ : eight .fst → Twelve.Z
  ψ = invEq comparison ∘ F.On.ψ h

  abstract
    on-integral : (x : coHomK 8) →
      ψ (cong Nine.ρ (Kn→ΩKn+1 8 x)) ≡ invEq comparison (fst (H.On.p₈ h) x)
    on-integral x = cong (invEq comparison) (F.On.on-integral h x)

  open P.On h using (red; φ; FibreLaw; factor)
  -- Both choices of relative sign suffice for the obstruction.
  -- With the usual normalization P¹ P¹ = 2 P², the second one is expected.
  Positive Negative Identity : Type₀
  Positive = (x : coHomK 4) → red x ≡ ψ (φ x)
  Negative = (x : coHomK 4) → red x ≡ ψ (sym (φ x))
  Identity = Positive ⊎ Negative

  abstract
    fibre : Identity → FibreLaw
    fibre (inl p) = factor ψ p
    fibre (inr p) = factor (ψ ∘ sym) p

Test : Type₀
Test = PT.∥ Σ[ h ∈ ThreeLaw ] On.Identity h ∥₁

abstract
  uniform : ((h : ThreeLaw) → PT.∥ On.Identity h ∥₁) → Test
  uniform id = PT.rec PT.squash₁ (λ h → PT.map (h ,_) (id h)) additive₃

  nonzero : Test → Nonzero
  nonzero e = R.nonzero (PT.map (λ { (h , p) → h , P.On.to-null h (On.fibre h p) }) e)
