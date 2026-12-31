{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeCalibratedBasis where

-- Three transgressions in total degree 60 account for the difference
-- between the cohomology of the comparison fibre and that of the base.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import ProbeBeforeSeven public using (Y)
import ProbeDecoder

q₃ : Y →∙ K 51
q₃ = fst , refl
q₅ : Y →∙ K 53
q₅ = (λ y → fst (snd y)) , refl

top : fst (H Y 54)
top = SqRed⁺ 52 2 (SqRed⁺ 51 1 ∣ q₃ ∣₂)
R : fst (H Y 55)
R = SqRed⁺ 51 4 ∣ q₃ ∣₂ +ₕ∙ SqRed⁺ 53 2 ∣ q₅ ∣₂

κ₁ κ₂ κ₃ : fst (H Y 60)
κ₁ = SqRed⁺ 54 6 top
κ₂ = SqRed⁺ 55 5 R
κ₃ = SqRed⁺ 56 4 (SqRed⁺ 55 1 R)

module S = ProbeDecoder.At (H Y 60) (At.red-two Y 60)
Reading = AbGroupHom (H Y 60) Scalars

Basis : {D : Pointed₀} → D →∙ Y → Reading → Reading → Reading → Type
Basis f e₁ e₂ e₃ = (z : fst (H Y 60)) → coHomFun∙ 60 f z ≡ 0ₕ∙ 60 →
  S.scale κ₁ (fst e₁ z) +ₕ∙ (S.scale κ₂ (fst e₂ z) +ₕ∙ S.scale κ₃ (fst e₃ z)) ≡ z
