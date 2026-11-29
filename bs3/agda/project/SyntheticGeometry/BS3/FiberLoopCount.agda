{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.FiberLoopCount where

-- Finite counting of actual set-truncated loops in a dependent sum.
-- Connectedness gives merely a coordinate in each loop fiber; only finite
-- choice is used to combine those coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.SumFin using (Fin; SumFin×≃; SumFin2≃Bool)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinSet→isSet)
import Cubical.Data.FinSet.FiniteChoice as FC
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)

module Construction {ℓB ℓE : Level} {B : Type ℓB} (E : B → Type ℓE)
  (b : B) (e : E b) (set-loops : isSet (b ≡ b))
  (connected : isConnected 2 (E b)) where

  Local = πGr 0 (E b , e) .fst
  Total = πGr 0 (Σ B E , (b , e)) .fst
  Over : (b ≡ b) → Type ℓE
  Over p = ST.∥ subst E p e ≡ e ∥₂

  loop-coordinates : Total ≃ Σ (b ≡ b) Over
  loop-coordinates = compEquiv
    (isoToEquiv (ST.setTruncIso (invIso (IsoΣPathTransportPathΣ (b , e) (b , e)))))
    (compEquiv (isoToEquiv ST.IsoSetTruncateSndΣ)
      (ST.setTruncIdempotent≃ (isSetΣ set-loops (λ _ → ST.squash₂))))

  fiber-coordinate : (p : b ≡ b) → PT.∥ Over p ≃ Local ∥₁
  fiber-coordinate p = Tr.rec PT.squash₁
    (λ q → PT.∣ isoToEquiv (ST.setTruncIso (equivToIso (compPathlEquiv (sym q)))) ∣₁)
    (isConnectedPath 1 connected (subst E p e) e .fst)

  based-sigma-loops : isFinSet (b ≡ b) → PT.∥ Total ≃ ((b ≡ b) × Local) ∥₁
  based-sigma-loops finite = PT.map
    (λ charts → compEquiv loop-coordinates (Σ-cong-equiv-snd charts))
    (FC.choice ((b ≡ b) , finite) (λ p → Over p ≃ Local) fiber-coordinate)

  count : {n k : ℕ} → PT.∥ (b ≡ b) ≃ Fin n ∥₁ → PT.∥ Local ≃ Fin k ∥₁
    → PT.∥ Total ≃ Fin (n · k) ∥₁
  count {n} {k} base-finite local-finite = PT.rec PT.squash₁
    (λ raw → PT.rec PT.squash₁
      (λ cb → PT.map (λ ce → compEquiv raw
        (compEquiv (Σ-cong-equiv cb (λ _ → ce)) (SumFin×≃ n k))) local-finite) base-finite)
    (based-sigma-loops (n , base-finite))

  count-two : {n : ℕ} → PT.∥ (b ≡ b) ≃ Fin n ∥₁ → PT.∥ Local ≃ Bool ∥₁
    → PT.∥ Total ≃ Fin (n · 2) ∥₁
  count-two base-finite local-two = count base-finite
    (PT.map (λ e → compEquiv e (invEquiv SumFin2≃Bool)) local-two)

module Marked {ℓB ℓY ℓV : Level} {B : Type ℓB} (Y : B → Type ℓY) (V : B → Type ℓV)
  (b : B) (y : Y b) (v : V b) (connected : isConnected 2 (Y b)) where

  private
    reordered : Σ (Σ B Y) (λ z → V (fst z)) ≃ Σ (Σ B V) (λ z → Y (fst z))
    reordered = isoToEquiv (iso (λ { ((b , y) , v) → (b , v) , y })
      (λ { ((b , v) , y) → (b , y) , v }) (λ _ → refl) (λ _ → refl))

    loop-reordering : πGr 0 (Σ (Σ B Y) (λ z → V (fst z)) , ((b , y) , v)) .fst
      ≃ πGr 0 (Σ (Σ B V) (λ z → Y (fst z)) , ((b , v) , y)) .fst
    loop-reordering = isoToEquiv (ST.setTruncIso (equivToIso (congEquiv reordered)))

  count : {n k : ℕ} → PT.∥ Path (Σ B V) (b , v) (b , v) ≃ Fin n ∥₁
    → PT.∥ πGr 0 (Y b , y) .fst ≃ Fin k ∥₁
    → PT.∥ πGr 0 (Σ (Σ B Y) (λ z → V (fst z)) , ((b , y) , v)) .fst ≃ Fin (n · k) ∥₁
  count {n} base-finite local-finite = PT.map (compEquiv loop-reordering)
    (Construction.count (λ z → Y (fst z)) (b , v) y
      (isFinSet→isSet (n , base-finite)) connected base-finite local-finite)

  count-two : {n : ℕ} → PT.∥ Path (Σ B V) (b , v) (b , v) ≃ Fin n ∥₁
    → PT.∥ πGr 0 (Y b , y) .fst ≃ Bool ∥₁
    → PT.∥ πGr 0 (Σ (Σ B Y) (λ z → V (fst z)) , ((b , y) , v)) .fst ≃ Fin (n · 2) ∥₁
  count-two base-finite local-two = count base-finite
    (PT.map (λ e → compEquiv e (invEquiv SumFin2≃Bool)) local-two)
