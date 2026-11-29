{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.CoverSpan where

-- Arbitrary-level connected-cover descent for a span in one universe.
-- The endpoint fibres are the actual homotopy fibres of truncation units.
-- Flattening recovers the original, untruncated pushout, with explicit
-- point computations for both vertex inclusions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration as Fibration using ()
open import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Pushout as Pushout
open import Cubical.HITs.Pushout.Flattening
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.ConnectedCover

private
  variable
    ℓ : Level

module Descent (n : ℕ) {X Y Z : Type ℓ}
  (f : X → Y) (g : X → Z)
  (f-truncated : isOfHLevelFun n f)
  (g-truncated : isOfHLevelFun n g) where

  module F = TruncatedMap n f f-truncated
  module G = TruncatedMap n g g-truncated

  overlap-equiv : (b : ∥ X ∥ (suc n))
    → Cover (suc n) Y (Trunc.map f b) ≃ Cover (suc n) Z (Trunc.map g b)
  overlap-equiv b = compEquiv (invEquiv (F.cover-equiv b)) (G.cover-equiv b)

  module D = FlatteningLemma (Trunc.map f) (Trunc.map g)
    (Cover (suc n) Y) (Cover (suc n) Z) overlap-equiv

  Base : Type ℓ
  Base = Pushout (Trunc.map {n = suc n} f) (Trunc.map {n = suc n} g)

  Family : Base → Type ℓ
  Family = D.E

  private
    middle-equiv : X ≃ F.Pullback
    middle-equiv = F.cartesian-map , F.cartesian-map-is-equiv

    left-equiv : Y ≃ Σ (∥ Y ∥ (suc n)) (Cover (suc n) Y)
    left-equiv = Fibration.totalEquiv ∣_∣ₕ

    right-equiv : Z ≃ Σ (∥ Z ∥ (suc n)) (Cover (suc n) Z)
    right-equiv = Fibration.totalEquiv ∣_∣ₕ

    left-square : left-equiv .fst ∘ f ≡ D.Σf ∘ middle-equiv .fst
    left-square = refl

    right-square : right-equiv .fst ∘ g ≡ D.Σg ∘ middle-equiv .fst
    right-square = funExt λ x → ΣPathP
      (refl , sym (cong (cover-map (suc n) g ∣ x ∣ₕ)
        (retEq (F.cover-equiv ∣ x ∣ₕ) (x , refl))))

    span-total-equiv : Pushout f g ≃ Pushout D.Σf D.Σg
    span-total-equiv = pushoutEquiv f g D.Σf D.Σg
      middle-equiv left-equiv right-equiv left-square right-square

  geometric-equiv : Pushout f g ≃ Σ Base Family
  geometric-equiv = compEquiv span-total-equiv (invEquiv D.flatten)

  total-equiv : Σ Base Family ≃ Pushout f g
  total-equiv = invEquiv geometric-equiv

  geometric-left : (y : Y)
    → geometric-equiv .fst (inl y) ≡ (inl ∣ y ∣ₕ , y , refl)
  geometric-left y = refl

  geometric-right : (z : Z)
    → geometric-equiv .fst (inr z) ≡ (inr ∣ z ∣ₕ , z , refl)
  geometric-right z = refl

  total-left : (b : ∥ Y ∥ (suc n)) (t : Cover (suc n) Y b)
    → total-equiv .fst (inl b , t) ≡ inl (t .fst)
  total-left b (y , p) = J
    (λ b p → total-equiv .fst (inl b , y , p) ≡ inl y)
    (retEq geometric-equiv (inl y)) p

  total-right : (b : ∥ Z ∥ (suc n)) (t : Cover (suc n) Z b)
    → total-equiv .fst (inr b , t) ≡ inr (t .fst)
  total-right b (z , p) = J
    (λ b p → total-equiv .fst (inr b , z , p) ≡ inr z)
    (retEq geometric-equiv (inr z)) p

  family-connected : (b : Base) → isConnected (suc n) (Family b)
  family-connected (inl y) = truncation-unit-connected (suc n) y
  family-connected (inr z) = truncation-unit-connected (suc n) z
  family-connected (push x i) =
    isProp→PathP {B = λ i → isConnected (suc n) (Family (push x i))}
      (λ _ → isPropIsContr)
      (truncation-unit-connected (suc n) (Trunc.map f x))
      (truncation-unit-connected (suc n) (Trunc.map g x)) i
