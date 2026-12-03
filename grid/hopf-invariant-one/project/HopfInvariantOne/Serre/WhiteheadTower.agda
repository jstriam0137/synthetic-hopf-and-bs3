{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadTower where

-- Actual Whitehead covers used in the finite-precision synthetic Serre
-- construction.  Stage q is the fiber over the basepoint of the
-- h-level-(q+1) truncation unit, hence the (q-1)-connected cover in the
-- usual convention.  Its structure maps are induced by truncation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Fiberwise using (fibers-total)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration using (fiberCong)
import Cubical.HITs.Truncation as Trunc
open Trunc using (hLevelTrunc; ∣_∣ₕ; isOfHLevelTrunc)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)

truncation-unit-connected : {ℓ : Level} {A : Type ℓ} (n : ℕ)
  → isConnectedFun (suc n) (∣_∣ₕ {A = A} {n = suc n})
truncation-unit-connected n = elim.isConnectedPrecompose ∣_∣ₕ (suc n)
  (λ P → (λ s → Trunc.elim (λ x → P x .snd) s) , λ s → refl)

module Construction {ℓ : Level} (A : Pointed ℓ) where

  truncated : ℕ → Pointed ℓ
  truncated n = hLevelTrunc (suc n) (typ A) , ∣ pt A ∣ₕ

  truncation-unit : (n : ℕ) → A →∙ truncated n
  truncation-unit n = ∣_∣ₕ , refl

  truncation-step : (n : ℕ) → truncated (suc n) →∙ truncated n
  truncation-step n .fst = Trunc.rec
    (isOfHLevelSuc (suc n) (isOfHLevelTrunc (suc n))) ∣_∣ₕ
  truncation-step n .snd = refl

  Cover : ℕ → Pointed ℓ
  Cover n = fiber∙ (truncation-unit n)

  projection : (n : ℕ) → Cover n →∙ A
  projection n = fst , refl

  step : (n : ℕ) → Cover (suc n) →∙ Cover n
  step n .fst (a , null) = a , cong (truncation-step n .fst) null
  step n .snd = refl

  projection-step : (n : ℕ)
    → projection n ∘∙ step n ≡ projection (suc n)
  projection-step n = ΣPathP (refl , sym (rUnit refl))

  cover-connected : (n : ℕ) → isConnected (suc n) (typ (Cover n))
  cover-connected n = truncation-unit-connected n ∣ pt A ∣ₕ

  truncation-step-connected : (n : ℕ) → isConnectedFun (suc n) (truncation-step n .fst)
  truncation-step-connected n = isConnectedFunCancel (truncation-unit (suc n) .fst) (truncation-step n .fst) n
    (isConnectedFunSubtr n 2 (truncation-unit (suc n) .fst) (truncation-unit-connected (suc n)))
    (truncation-unit-connected n)

  first-cover-iso : Iso (typ (Cover 0)) (typ A)
  first-cover-iso .Iso.fun = fst
  first-cover-iso .Iso.inv a = a , isOfHLevelTrunc 1 ∣ a ∣ₕ ∣ pt A ∣ₕ
  first-cover-iso .Iso.sec a = refl
  first-cover-iso .Iso.ret (a , null) = Σ≡Prop
    (λ a → isProp→isSet (isOfHLevelTrunc 1) ∣ a ∣ₕ ∣ pt A ∣ₕ) refl

  first-cover-equivalence : Cover 0 ≃∙ A
  first-cover-equivalence = isoToEquiv first-cover-iso , refl

  cover-contractible : (n : ℕ) → isOfHLevel (suc n) (typ A)
    → isContr (typ (Cover n))
  cover-contractible n hA = isoToIsEquiv (invIso (Trunc.truncIdempotentIso (suc n) hA))
    .equiv-proof ∣ pt A ∣ₕ

  Layer : ℕ → Pointed ℓ
  Layer n = fiber∙ (step n)

  -- The actual fiber of the map of connected covers is the loop of
  -- the fiber of the successive truncation map.  This uses the general
  -- fiber-of-total-map theorem followed by the path-space fiber theorem.
  layer-loop-iso : (n : ℕ)
    → Iso (typ (Layer n)) (typ (Ω (fiber∙ (truncation-step n))))
  layer-loop-iso n = compIso
    (fibers-total
      (λ a → ∣_∣ₕ {n = suc (suc n)} a ≡ ∣ pt A ∣ₕ)
      (λ a → ∣_∣ₕ {n = suc n} a ≡ ∣ pt A ∣ₕ)
      (λ a → cong (truncation-step n .fst)))
    (pathToIso (fiberCong (truncation-step n .fst) refl))

  layer-connected : (n : ℕ) → isConnected n (typ (Layer n))
  layer-connected n = isConnectedRetractFromIso n (layer-loop-iso n)
    (isConnectedPath n (truncation-step-connected n ∣ pt A ∣ₕ) _ _)

  layer-truncated : (n : ℕ) → isOfHLevel (suc n) (typ (Layer n))
  layer-truncated n = isOfHLevelRetractFromIso (suc n) (layer-loop-iso n)
    (isOfHLevelPath' (suc n)
      (isOfHLevelΣ (suc (suc n)) (isOfHLevelTrunc (suc (suc n)))
        (λ x → isOfHLevelSuc (suc n)
          (isOfHLevelPath (suc n) (isOfHLevelTrunc (suc n)) _ _))) _ _)
