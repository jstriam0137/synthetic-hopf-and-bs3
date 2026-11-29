{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.ConnectedCover where

-- The naturality square of (suc n)-truncation is cartesian when the
-- vertical map has n-truncated fibres, using Cubical's h-level indexing.
-- Thus the ordinary 2-connected-cover case uses n = 3, not n = 1.
-- No strict types, strict equality, project axioms or assumed descent
-- interface are used: the family is extended into the universe of n-types.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Equiv.Fiberwise as Fiberwise
  using ()
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration as Fibration using ()
open import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Connected as Connected

private
  variable
    ℓ ℓ' : Level

truncation-unit-connected : (n : ℕ) {X : Type ℓ}
  → isConnectedFun n (∣_∣ₕ {A = X} {n = n})
truncation-unit-connected n =
  Connected.elim.isConnectedPrecompose ∣_∣ₕ n
    (λ P → (λ s → Trunc.elim (λ z → P z .snd) s)
      , (λ s → funExt (Trunc.elimₕ n)))

Cover : (n : ℕ) (X : Type ℓ) → ∥ X ∥ n → Type ℓ
Cover n X = fiber (∣_∣ₕ {A = X} {n = n})

cover-map : (n : ℕ) {X : Type ℓ} {Y : Type ℓ'} (f : X → Y)
  → (b : ∥ X ∥ n) → Cover n X b → Cover n Y (Trunc.map f b)
cover-map zero f b (x , p) = f x , refl
cover-map (suc n) f b (x , p) = f x , cong (Trunc.map f) p

module TruncatedMap (n : ℕ) {X : Type ℓ} {Y : Type ℓ'}
  (f : X → Y) (truncated : isOfHLevelFun n f) where

  Family : ∥ Y ∥ (suc n) → TypeOfHLevel (ℓ-max ℓ ℓ') n
  Family = Trunc.rec (isOfHLevelTypeOfHLevel n)
    (λ y → fiber f y , truncated y)

  Total : Type (ℓ-max ℓ ℓ')
  Total = Σ[ b ∈ ∥ Y ∥ (suc n) ] Family b .fst

  total-level : isOfHLevel (suc n) Total
  total-level = isOfHLevelΣ (suc n) (isOfHLevelTrunc (suc n))
    (λ b → isOfHLevelSuc n (Family b .snd))

  to-total : ∥ X ∥ (suc n) → Total
  to-total = Trunc.rec total-level (λ x → ∣ f x ∣ₕ , x , refl)

  from-total : Total → ∥ X ∥ (suc n)
  from-total (b , v) =
    Trunc.elim {B = λ b → Family b .fst → ∥ X ∥ (suc n)}
      (λ b → isOfHLevelΠ (suc n) (λ _ → isOfHLevelTrunc (suc n)))
      (λ y v → ∣ v .fst ∣ₕ) b v

  to-from : (t : Total) → to-total (from-total t) ≡ t
  to-from (b , v) =
    Trunc.elim {B = λ b → (v : Family b .fst)
      → to-total (from-total (b , v)) ≡ (b , v)}
      (λ b → isOfHLevelΠ (suc n)
        (λ v → isOfHLevelPath (suc n) total-level _ _))
      (λ y v i → ∣ v .snd i ∣ₕ , v .fst , (λ j → v .snd (i ∧ j)))
      b v

  from-to : (b : ∥ X ∥ (suc n)) → from-total (to-total b) ≡ b
  from-to = Trunc.elim
    (λ b → isOfHLevelPath (suc n) (isOfHLevelTrunc (suc n)) _ _)
    (λ x → refl)

  abstract
    to-total-is-equiv : isEquiv to-total
    to-total-is-equiv = isoToIsEquiv (iso to-total from-total to-from from-to)

  total-equiv : ∥ X ∥ (suc n) ≃ Total
  total-equiv = to-total , to-total-is-equiv

  projection : (b : ∥ X ∥ (suc n))
    → to-total b .fst ≡ Trunc.map f b
  projection = Trunc.elim
    (λ b → isOfHLevelPath (suc n) (isOfHLevelTrunc (suc n)) _ _)
    (λ x → refl)

  -- The canonical comparison on the vertical fibres of the square.
  fibre-map : (y : Y) → fiber f y
    → fiber (Trunc.map {n = suc n} f) ∣ y ∣ₕ
  fibre-map y (x , p) = ∣ x ∣ₕ , cong ∣_∣ₕ p

  fibre-readback : (y : Y)
    → fiber (Trunc.map {n = suc n} f) ∣ y ∣ₕ ≃ fiber f y
  fibre-readback y =
    compEquiv
      (Σ-cong-equiv-snd (λ b → compPathlEquiv (projection b)))
      (compEquiv
        (Σ-cong-equiv-fst total-equiv)
        (Fibration.fiberEquiv (λ b → Family b .fst) ∣ y ∣ₕ))

  abstract
    fibre-readback-computes : (x : X) {y : Y} (p : f x ≡ y)
      → fibre-readback y .fst (fibre-map y (x , p)) ≡ (x , p)
    fibre-readback-computes x = J
      (λ y p → fibre-readback y .fst (fibre-map y (x , p)) ≡ (x , p))
      (cong (λ (p : ∣ f x ∣ₕ ≡ ∣ f x ∣ₕ) →
         subst (λ b → Family b .fst) p (x , refl))
         (sym (lUnit (refl {x = ∣ f x ∣ₕ})))
        ∙ transportRefl {A = fiber f (f x)} (x , refl))

    fibre-map-is-equiv : (y : Y) → isEquiv (fibre-map y)
    fibre-map-is-equiv y =
      lCancelIsEquiv (fibre-readback y .fst) (fibre-map y)
        (subst isEquiv
          (sym (funExt (λ v → fibre-readback-computes (v .fst) (v .snd))))
          (idIsEquiv (fiber f y)))
        (fibre-readback y .snd)

  fibre-equiv : (y : Y)
    → fiber f y ≃ fiber (Trunc.map {n = suc n} f) ∣ y ∣ₕ
  fibre-equiv y = fibre-map y , fibre-map-is-equiv y

  Pullback : Type (ℓ-max ℓ ℓ')
  Pullback = Σ[ b ∈ ∥ X ∥ (suc n) ] Cover (suc n) Y (Trunc.map f b)

  private
    swap-iso : Iso
      (Σ[ y ∈ Y ] fiber (Trunc.map {n = suc n} f) ∣ y ∣ₕ)
      Pullback
    Iso.fun swap-iso (y , b , p) = b , y , sym p
    Iso.inv swap-iso (b , y , p) = y , b , sym p
    Iso.sec swap-iso _ = refl
    Iso.ret swap-iso _ = refl

  cartesian-equiv : X ≃ Pullback
  cartesian-equiv =
    compEquiv (Fibration.totalEquiv f)
      (compEquiv (Σ-cong-equiv-snd fibre-equiv) (isoToEquiv swap-iso))

  cartesian-map : X → Pullback
  cartesian-map x = ∣ x ∣ₕ , f x , refl

  abstract
    cartesian-map-is-equiv : isEquiv cartesian-map
    cartesian-map-is-equiv = cartesian-equiv .snd

  private
    total-cover-map : Σ (∥ X ∥ (suc n)) (Cover (suc n) X) → Pullback
    total-cover-map (b , t) = b , cover-map (suc n) f b t

    total-cover-is-equiv : isEquiv total-cover-map
    total-cover-is-equiv =
      rCancelIsEquiv total-cover-map
        (Fibration.totalEquiv (∣_∣ₕ {A = X} {n = suc n}) .fst)
        cartesian-map-is-equiv
        (Fibration.totalEquiv (∣_∣ₕ {A = X} {n = suc n}) .snd)

  abstract
    cover-map-is-equiv : (b : ∥ X ∥ (suc n))
      → isEquiv (cover-map (suc n) f b)
    cover-map-is-equiv =
      Fiberwise.fiberEquiv (Cover (suc n) X)
        (λ b → Cover (suc n) Y (Trunc.map f b))
        (cover-map (suc n) f) total-cover-is-equiv

  cover-equiv : (b : ∥ X ∥ (suc n))
    → Cover (suc n) X b ≃ Cover (suc n) Y (Trunc.map f b)
  cover-equiv b = cover-map (suc n) f b , cover-map-is-equiv b

  module ConnectedSource (connected : isConnected (suc n) X) (x₀ : X) where

    private
      source-cover-equiv : X ≃ Cover (suc n) X ∣ x₀ ∣ₕ
      source-cover-equiv = invEquiv
        (Σ-contractSnd
          (λ x → isContr→isContrPath connected ∣ x ∣ₕ ∣ x₀ ∣ₕ))

      source-cover-point : source-cover-equiv .fst x₀ ≡ (x₀ , refl)
      source-cover-point = ΣPathP
        (refl , isContr→isProp
          (isContr→isContrPath connected ∣ x₀ ∣ₕ ∣ x₀ ∣ₕ) _ refl)

    connected-source-equiv : X ≃ Cover (suc n) Y ∣ f x₀ ∣ₕ
    connected-source-equiv = compEquiv source-cover-equiv (cover-equiv ∣ x₀ ∣ₕ)

    connected-source-point : connected-source-equiv .fst x₀ ≡ (f x₀ , refl)
    connected-source-point = cong (cover-map (suc n) f ∣ x₀ ∣ₕ) source-cover-point

