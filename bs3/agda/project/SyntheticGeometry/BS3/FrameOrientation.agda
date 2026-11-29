{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FrameOrientation where

-- A produced integral chart component orients every actual direction
-- circle.  Only set-truncated choices are eliminated into sets; no
-- global choice of an untruncated sphere chart is made.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.HITs.S1 using (S¹; base)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.BS3.Polar.CircleTruncation
import SyntheticGeometry.BS3.AxisFrames as Frames

Orientation : {ℓ : Level} → Type ℓ → Type ℓ
Orientation D = ST.∥ S¹ ≃ D ∥₂

SpinCoefficient : Type₀
SpinCoefficient = Coefficient S¹

spin-point : SpinCoefficient
spin-point = ∣ north ∣ₕ

spin-connected : isConnected 3 SpinCoefficient
spin-connected = coefficient-connected S¹ PT.∣ idEquiv S¹ ∣₁

private
  extend-set : {ℓ ℓ' : Level} {X : Type ℓ} (point : X)
    → isConnected 3 X → (P : X → Type ℓ') → ((x : X) → isSet (P x))
    → P point → (x : X) → P x
  extend-set point connected P set-P value = Iso.inv
    (elim.isIsoPrecompose (λ (_ : Unit) → point) 2 (λ x → P x , set-P x)
      (isConnectedPoint 2 connected point)) (λ _ → value)

  anchored : Orientation (spin-point ≡ spin-point)
  anchored = ST.∣ circle-unit (S¹ , base) PT.∣ idEquiv S¹ ∣₁ .fst ∣₂

path-orientation : (a b : SpinCoefficient) → Orientation (a ≡ b)
path-orientation = extend-set spin-point spin-connected
  (λ a → (b : SpinCoefficient) → Orientation (a ≡ b))
  (λ a → isSetΠ (λ b → ST.squash₂))
  (extend-set spin-point spin-connected (λ b → Orientation (spin-point ≡ b))
    (λ _ → ST.squash₂) anchored)

module FromDegree (V : Type₀) (anti : V → V)
  (degree : ∥ (V → SpinCoefficient) ∥ 2)
  (charts : PT.∥ Σ[ e ∈ V ≃ S₊ 2 ] degree ≡ ∣ ∣_∣ₕ ∘ e .fst ∣ₕ ∥₁) where

  Classes : Type₀
  Classes = Σ[ f ∈ (V → SpinCoefficient) ] ∣ f ∣ₕ ≡ degree

  extension : Classes → ∥ V ∥ 4 → SpinCoefficient
  extension f = Trunc.rec (Trunc.isOfHLevelTrunc 4) (f .fst)

  extension-is-equiv : (f : Classes) → isEquiv (extension f)
  extension-is-equiv f = PT.rec (isPropIsEquiv (extension f))
    (λ { (e , q) → Trunc.rec (isPropIsEquiv (extension f))
      (λ p → subst isEquiv
        (sym (cong (Trunc.rec (Trunc.isOfHLevelTrunc 4)) p))
        (isoToEquiv (Trunc.mapCompIso {n = 4} (equivToIso e)) .snd))
      (Iso.fun (Trunc.PathIdTruncIso 1) (f .snd ∙ q)) }) charts

  degree-equivalence : Classes → ∥ V ∥ 4 ≃ SpinCoefficient
  degree-equivalence f = extension f , extension-is-equiv f

  private
    oriented-by-class : (f : Classes) (x : V) → Orientation (Frames.Intrinsic.Direction anti x)
    oriented-by-class f x = ST.map
      (λ e → compEquiv e (invEquiv (congEquiv {x = ∣ x ∣ₕ} {y = ∣ anti x ∣ₕ} (degree-equivalence f))))
      (path-orientation (extension f ∣ x ∣ₕ) (extension f ∣ anti x ∣ₕ))

  direction-orientation : (x : V) → Orientation (Frames.Intrinsic.Direction anti x)
  direction-orientation x = Trunc.rec ST.squash₂ (λ f → oriented-by-class f x)
    (truncation-unit-connected 2 degree .fst)
