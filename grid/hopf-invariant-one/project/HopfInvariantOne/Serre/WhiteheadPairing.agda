{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadPairing where

-- Actual pairings of the positive Whitehead covers, with the output
-- cover degree explicit. The range k ≤ (p+1)+(q+1) is the proved
-- connectivity range of the actual smash, not a pairing hypothesis.
-- The step squares are full equalities of pointed maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→refl_; _⋀∙→refl_)
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfInvariantOne.Serre.SmashConnected
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.ConnectedLiftCoherence as Lift
import HopfInvariantOne.Serre.StrictPointedMaps as Strict

module Construction {ℓ : Level} (A B C : Pointed ℓ) (μ : (A ⋀∙ B) →∙ C) where
  module WA = Whitehead.Construction A
  module WB = Whitehead.Construction B
  module WC = Whitehead.Construction C

  sum : ℕ → ℕ → ℕ
  sum p q = suc p + suc q

  Domain : ℕ → ℕ → Pointed ℓ
  Domain p q = WA.Cover (suc p) ⋀∙ WB.Cover (suc q)

  projection : (p q : ℕ) → Domain p q →∙ A ⋀∙ B
  projection p q = WA.projection (suc p) .fst ⋀∙→refl WB.projection (suc q) .fst

  base : (p q : ℕ) → Domain p q →∙ C
  base p q = Strict.precompose (projection p q .fst) μ

  domain-connected : (p q k : ℕ) → k ≤ sum p q
    → isConnected (suc k) (typ (Domain p q))
  domain-connected p q k bound = connected-down (suc k) (suc (sum p q))
    (suc-≤-suc bound)
    (smash-connected (WA.Cover (suc p)) (WB.Cover (suc q)) p q
      (WA.cover-connected (suc p)) (WB.cover-connected (suc q)))

  module L (p q k : ℕ) (bound : k ≤ sum p q) =
    Lift.Construction (Domain p q) C k (domain-connected p q k bound)

  pairing : (p q k : ℕ) → k ≤ sum p q → Domain p q →∙ WC.Cover k
  pairing p q k bound = L.map p q k bound (base p q)

  pairing-projection : (p q k : ℕ) (bound : k ≤ sum p q)
    → WC.projection k ∘∙ pairing p q k bound ≡ base p q
  pairing-projection p q k bound = L.projection-square p q k bound (base p q)

  left-step : (p q : ℕ) → Domain (suc p) q →∙ Domain p q
  left-step p q = WA.step (suc p) .fst ⋀∙→refl (λ x → x)

  right-step : (p q : ℕ) → Domain p (suc q) →∙ Domain p q
  right-step p q = (λ x → x) ⋀∙→refl WB.step (suc q) .fst

  base-left : (p q : ℕ)
    → base (suc p) q ≡ Strict.precompose (left-step p q .fst) (base p q)
  base-left p q = sym (Strict.smash-precompose
    (WA.step (suc p) .fst) (λ x → x)
    (WA.projection (suc p) .fst) (WB.projection (suc q) .fst) μ)

  base-right : (p q : ℕ)
    → base p (suc q) ≡ Strict.precompose (right-step p q .fst) (base p q)
  base-right p q = sym (Strict.smash-precompose
    (λ x → x) (WB.step (suc q) .fst)
    (WA.projection (suc p) .fst) (WB.projection (suc q) .fst) μ)

  left-cell : (p q k : ℕ) (lower : k ≤ sum p q) (upper : suc k ≤ sum (suc p) q)
    → Strict.postcompose (pairing (suc p) q (suc k) upper) (WC.step k .fst)
      ≡ Strict.precompose (left-step p q .fst) (pairing p q k lower)
  left-cell p q k lower upper = L.path (suc p) q k (≤-trans ≤-sucℕ upper)
    _ _ (base-left p q)

  right-cell : (p q k : ℕ) (lower : k ≤ sum p q) (upper : suc k ≤ sum p (suc q))
    → Strict.postcompose (pairing p (suc q) (suc k) upper) (WC.step k .fst)
      ≡ Strict.precompose (right-step p q .fst) (pairing p q k lower)
  right-cell p q k lower upper = L.path p (suc q) k (≤-trans ≤-sucℕ upper)
    _ _ (base-right p q)

  left-square : (p q k : ℕ) (lower : k ≤ sum p q) (upper : suc k ≤ sum (suc p) q)
    → WC.step k ∘∙ pairing (suc p) q (suc k) upper
      ≡ pairing p q k lower ∘∙ left-step p q
  left-square p q k lower upper =
    Strict.postcompose-comparison (pairing (suc p) q (suc k) upper) (WC.step k .fst)
    ∙ left-cell p q k lower upper
    ∙ sym (Strict.precompose-comparison (left-step p q .fst) (pairing p q k lower))

  right-square : (p q k : ℕ) (lower : k ≤ sum p q) (upper : suc k ≤ sum p (suc q))
    → WC.step k ∘∙ pairing p (suc q) (suc k) upper
      ≡ pairing p q k lower ∘∙ right-step p q
  right-square p q k lower upper =
    Strict.postcompose-comparison (pairing p (suc q) (suc k) upper) (WC.step k .fst)
    ∙ right-cell p q k lower upper
    ∙ sym (Strict.precompose-comparison (right-step p q .fst) (pairing p q k lower))
