{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.SpinNorm where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
import Cubical.ZCohomology.Properties as Integral
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.LowerGeometry.SpinCoefficient as Code

module Norm {ℓ : Level} (V : Type ℓ) (anti : V → V)
  (cancel : (f : V → typ (Ω (coHomK-ptd 3)))
    → PT.∥ Path (V → Code.Loop3) (λ x → f x ∙ f (anti x)) (λ _ → refl) ∥₁) where
  zero : V → K.K
  zero _ = K.point
  norm : (V → K.K) → V → K.K
  norm f x = f x +ₖ f (anti x)
  abstract
    reflected-norm-null : (f : V → K.K)
      → ((x : V) → Code.encode (f x) ∙ Code.encode (f (anti x)) ≡ refl)
      → norm f ≡ zero
    reflected-norm-null f q = funExt λ x → Code.injective (norm f x) K.point
      (Code.hom (f x) (f (anti x)) ∙ q x ∙ sym Code.at-zero)
  abstract
    norm-null : (f : V → K.K) → PT.∥ norm f ≡ zero ∥₁
    norm-null f = PT.map
      (λ (q : Path (V → Code.Loop3)
          (λ x → Code.encode (f x) ∙ Code.encode (f (anti x))) (λ _ → refl))
        → reflected-norm-null f (funExt⁻ q))
      (cancel (Code.encode ∘ f))
  abstract
    norm-component : (d : Tr.∥ (V → K.K) ∥ 2) → Tr.map norm d ≡ Tr.∣ zero ∣ₕ
    norm-component = Tr.elim {A = V → K.K} {n = 2}
      {B = λ d → Tr.map norm d ≡ Tr.∣ zero ∣ₕ}
      (λ d → isProp→isSet (Tr.isOfHLevelTrunc 2 (Tr.map norm d) Tr.∣ zero ∣ₕ))
      (λ f → PT.rec
        {A = norm f ≡ zero}
        {P = Tr.∣ norm f ∣ₕ ≡ Tr.∣_∣ₕ {n = 2} zero}
        (Tr.isOfHLevelTrunc 2 _ _)
        (cong (Tr.∣_∣ₕ {n = 2})) (norm-null f))
