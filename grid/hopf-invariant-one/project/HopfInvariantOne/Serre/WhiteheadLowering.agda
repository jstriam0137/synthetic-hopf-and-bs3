{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadLowering where

-- Canonical maps between arbitrary comparable actual Whitehead covers.
-- These maps preserve the underlying point judgmentally. Their
-- agreement with each original tower step and with composition is
-- proved by the actual connected-cover universal property.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.HITs.Truncation as Trunc
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.ConnectedLiftCoherence as Lift
import HopfInvariantOne.Serre.StrictPointedMaps as Strict
open import HopfInvariantOne.Serre.SmashConnected using (connected-down)

private
  hlevel-up : {ℓ : Level} {A : Type ℓ} (n m : ℕ) → n ≤ m
    → isOfHLevel n A → isOfHLevel m A
  hlevel-up n m (d , equal) h = subst (λ k → isOfHLevel k _)
    equal (isOfHLevelPlus d h)

module Construction {ℓ : Level} (A : Pointed ℓ) where
  module W = Whitehead.Construction A

  truncation : (n m : ℕ) → n ≤ m → W.truncated m →∙ W.truncated n
  truncation n m bound .fst = Trunc.rec
    (hlevel-up (suc n) (suc m) (suc-≤-suc bound) (Trunc.isOfHLevelTrunc (suc n)))
    Trunc.∣_∣ₕ
  truncation n m bound .snd = refl

  lower : (n m : ℕ) → n ≤ m → W.Cover m →∙ W.Cover n
  lower n m bound .fst (a , null) = a , cong (truncation n m bound .fst) null
  lower n m bound .snd = refl

  projection : (n m : ℕ) (bound : n ≤ m)
    → W.projection n ∘∙ lower n m bound ≡ W.projection m
  projection n m bound = ΣPathP (refl , sym (rUnit refl))

  module L (n m : ℕ) (bound : n ≤ m) = Lift.Construction (W.Cover m) A n
    (connected-down (suc n) (suc m) (suc-≤-suc bound) (W.cover-connected m))

  identity : (n : ℕ) (bound : n ≤ n) → lower n n bound ≡ id∙ (W.Cover n)
  identity n bound = L.path n n bound _ _ refl

  step : (n : ℕ) (bound : n ≤ suc n) → lower n (suc n) bound ≡ W.step n
  step n bound = L.path n (suc n) bound _ _ refl

  composition : (n m k : ℕ) (nm : n ≤ m) (mk : m ≤ k) (nk : n ≤ k)
    → Strict.postcompose (lower m k mk) (lower n m nm .fst) ≡ lower n k nk
  composition n m k nm mk nk = L.path n k nk _ _ refl

  ordinary-composition : (n m k : ℕ) (nm : n ≤ m) (mk : m ≤ k) (nk : n ≤ k)
    → lower n m nm ∘∙ lower m k mk ≡ lower n k nk
  ordinary-composition n m k nm mk nk =
    Strict.postcompose-comparison (lower m k mk) (lower n m nm .fst)
    ∙ composition n m k nm mk nk

  tower-power : (r n : ℕ) → W.Cover (r + n) →∙ W.Cover n
  tower-power zero n = id∙ (W.Cover n)
  tower-power (suc r) n = tower-power r n ∘∙ W.step (r + n)

  power-agreement : (r n : ℕ) → lower n (r + n) (r , refl) ≡ tower-power r n
  power-agreement zero n = identity n (0 , refl)
  power-agreement (suc r) n =
    sym (ordinary-composition n (r + n) (suc (r + n)) (r , refl) ≤-sucℕ (suc r , refl))
    ∙ cong₂ _∘∙_ (power-agreement r n) (step (r + n) ≤-sucℕ)
