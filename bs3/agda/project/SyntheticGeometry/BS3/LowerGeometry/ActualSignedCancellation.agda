{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualSignedCancellation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.LowerGeometry.SignedCancellation as SC

module LoopTarget {ℓ : Level} (V : Pointed ℓ) (connected : isConnected 2 (typ (Ω V))) where
  Loops = typ (Ω V)
  module Standard = SC.LoopTarget V connected using (standard-loop-norm)

  Signs : C.SignedShape → Type₀
  Signs (I , L) = (i : I) → PT.∥ L i ≃ Bool ∥₁

  Cancellation : C.SignedShape → Type ℓ
  Cancellation (I , L) = (signs : Signs (I , L))
    (f : F.Signed.ConeRealization I L → Loops)
    → PT.∥ f ∘ A.Signed.antipode I L signs .fst ≡ sym ∘ f ∥₁

  cancellation-is-prop : (shape : C.SignedShape) → isProp (Cancellation shape)
  cancellation-is-prop shape = isPropΠ λ _ → isPropΠ λ _ → PT.squash₁

  standard : Cancellation C.standard-shape
  standard signs f = subst
    (λ h → PT.∥ f ∘ A.Signed.antipode S.Axis (λ _ → Bool) h .fst ≡ sym ∘ f ∥₁)
    (isPropΠ (λ _ → PT.squash₁) (λ _ → PT.∣ idEquiv Bool ∣₁) signs)
    (Standard.standard-loop-norm f)

  signed-loop-norm : (I : Type₀) (L : I → Type₀)
    → PT.∥ (I , L) ≡ C.standard-shape ∥₁ → Cancellation (I , L)
  signed-loop-norm I L = PT.rec (cancellation-is-prop (I , L))
    (λ p → subst Cancellation (sym p) standard)

  actual-shape : (U : C.Base) → PT.∥ C.shape U ≡ C.standard-shape ∥₁
  actual-shape U = PT.map
    (λ p → sym (cong C.shape p) ∙ C.shape-at-origin) (C.T.path-from-origin U)

  actual-loop-norm : (U : C.Base) (f : C.FlagFamily U → Loops)
    → PT.∥ f ∘ A.reflection U .fst ≡ sym ∘ f ∥₁
  actual-loop-norm U = signed-loop-norm (C.Axes U) (C.Signs U)
    (actual-shape U) (C.signs-locally U)

  actual-sum-null : (U : C.Base) (f : C.FlagFamily U → Loops)
    → PT.∥ (λ x → f x ∙ f (A.reflection U .fst x)) ≡ (λ _ → refl) ∥₁
  actual-sum-null U f = PT.map
    (λ q → funExt λ x → cong (f x ∙_) (funExt⁻ q x) ∙ rCancel (f x))
    (actual-loop-norm U f)
