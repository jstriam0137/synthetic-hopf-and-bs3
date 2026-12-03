{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteTruncProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
import Cubical.HITs.SetTruncation as ST

private
  split : {n : ℕ} (A : F.Fin (suc n) → Type₀) → A F.zero → ((i : F.Fin n) → A (F.suc i)) → (i : F.Fin (suc n)) → A i
  split A x y F.zero = x
  split A x y (F.suc i) = y i

read : {n : ℕ} (A : F.Fin n → Type₀) → ST.∥ ((i : F.Fin n) → A i) ∥₂ → (i : F.Fin n) → ST.∥ A i ∥₂
read A c i = ST.map (λ f → f i) c

choose : (n : ℕ) (A : F.Fin n → Type₀) → ((i : F.Fin n) → ST.∥ A i ∥₂) → ST.∥ ((i : F.Fin n) → A i) ∥₂
choose zero A u = ST.∣ (λ ()) ∣₂
choose (suc n) A u = ST.rec2 ST.squash₂ (λ a v → ST.∣ split A a v ∣₂)
  (u F.zero) (choose n (λ i → A (F.suc i)) (λ i → u (F.suc i)))

private
  true : (n : ℕ) (A : F.Fin n → Type₀) (f : (i : F.Fin n) → A i) → choose n A (λ i → ST.∣ f i ∣₂) ≡ ST.∣ f ∣₂
  true zero A f = cong ST.∣_∣₂ (funExt λ ())
  true (suc n) A f = cong (ST.rec2 ST.squash₂ (λ a v → ST.∣ split A a v ∣₂) ST.∣ f F.zero ∣₂)
    (true n (λ i → A (F.suc i)) (λ i → f (F.suc i))) ∙ cong ST.∣_∣₂ (funExt λ { F.zero → refl ; (F.suc i) → refl })
  initial : {n : ℕ} (A : F.Fin (suc n) → Type₀) (a : ST.∥ A F.zero ∥₂) (v : ST.∥ ((i : F.Fin n) → A (F.suc i)) ∥₂) →
    ST.map (λ f → f F.zero) (ST.rec2 ST.squash₂ (λ a v → ST.∣ split A a v ∣₂) a v) ≡ a
  initial A = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl
  following : {n : ℕ} (A : F.Fin (suc n) → Type₀) (i : F.Fin n) (a : ST.∥ A F.zero ∥₂) (v : ST.∥ ((i : F.Fin n) → A (F.suc i)) ∥₂) →
    ST.map (λ f → f (F.suc i)) (ST.rec2 ST.squash₂ (λ a v → ST.∣ split A a v ∣₂) a v) ≡ ST.map (λ f → f i) v
  following A i = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl
  reads : (n : ℕ) (A : F.Fin n → Type₀) (z : (i : F.Fin n) → ST.∥ A i ∥₂) (i : F.Fin n) → read A (choose n A z) i ≡ z i
  reads (suc n) A z F.zero = initial A (z F.zero) (choose n (λ i → A (F.suc i)) (λ i → z (F.suc i)))
  reads (suc n) A z (F.suc i) = following A i (z F.zero) (choose n (λ i → A (F.suc i)) (λ i → z (F.suc i)))
    ∙ reads n (λ j → A (F.suc j)) (λ j → z (F.suc j)) i

coordinates : (n : ℕ) (A : F.Fin n → Type₀) → Iso (ST.∥ ((i : F.Fin n) → A i) ∥₂) ((i : F.Fin n) → ST.∥ A i ∥₂)
Iso.fun (coordinates n A) = read A
Iso.inv (coordinates n A) = choose n A
Iso.sec (coordinates n A) v = funExt (reads n A v)
Iso.ret (coordinates n A) = ST.elim (λ _ → ST.isSetPathImplicit) (true n A)
