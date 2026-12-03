{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.BoundedGradedLabelSlices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_; <→<ᵗ; isProp<ᵗ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Data.Sigma using (_×_; fiberProjIso)

module At (D : ℕ) (L : ℕ → Type₀) (orders : ∀ t → isFinOrd (L t)) where
  Family : ℕ → Type₀
  Family t = (t <ᵗ suc D) × L t
  All = Σ ℕ Family
  weight : All → ℕ
  weight = fst
  private
    nested : Iso (Σ (Fin (suc D)) (λ j → L (j .fst))) All
    Iso.fun nested ((t , b) , v) = t , b , v
    Iso.inv nested (t , b , v) = (t , b) , v
    Iso.sec nested _ = refl
    Iso.ret nested _ = refl
  enumeration : isFinOrd All
  enumeration = EquivPresIsFinOrd (isoToEquiv nested) (isFinOrdΣ (Fin (suc D))
    (suc D , invEquiv (SumFin≃Fin (suc D))) _ (λ j → orders (j .fst)))
  Slice : ℕ → Type₀
  Slice t = Σ All (λ j → weight j ≡ t)
  module Row (t : ℕ) (within : t ≤ D) where
    bound : t <ᵗ suc D
    bound = <→<ᵗ {n = t} {m = suc D} (suc-≤-suc within)
    private
      discard : Iso (L t) (Family t)
      Iso.fun discard v = bound , v
      Iso.inv discard = snd
      Iso.sec discard (b , v) i = isProp<ᵗ {n = t} {m = suc D} bound b i , v
      Iso.ret discard _ = refl
    rows : Iso (L t) (Slice t)
    rows = compIso discard (fiberProjIso ℕ Family t)
    slot : L t → All
    slot v = t , bound , v
    inserted : (v : L t) → Iso.fun rows v ≡ (slot v , refl)
    inserted _ = refl
