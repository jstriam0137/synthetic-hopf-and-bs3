{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridFiniteSets where

-- Literal finiteness of the supplied grid and its three-valued label table.
-- No enumeration of the large product grid is normalized by these proofs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎; isFinSet×; isFinSetΠ)
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
import Cubical.Data.FinData as F
import Cubical.Data.Vec.Properties as V
open import Hopf.Geometry.GridCells using (LineCell; Cell)
open import Hopf.Geometry.GridBoxes using (Side; low; high; Mode; open-axis; pin; Rectangle)

modeIso : Iso Mode (F.Fin 3)
Iso.fun modeIso open-axis = F.zero
Iso.fun modeIso (pin low) = F.suc F.zero
Iso.fun modeIso (pin high) = F.suc (F.suc F.zero)
Iso.inv modeIso F.zero = open-axis
Iso.inv modeIso (F.suc F.zero) = pin low
Iso.inv modeIso (F.suc (F.suc F.zero)) = pin high
Iso.inv modeIso (F.suc (F.suc (F.suc ())))
Iso.sec modeIso F.zero = refl
Iso.sec modeIso (F.suc F.zero) = refl
Iso.sec modeIso (F.suc (F.suc F.zero)) = refl
Iso.sec modeIso (F.suc (F.suc (F.suc ())))
Iso.ret modeIso open-axis = refl
Iso.ret modeIso (pin low) = refl
Iso.ret modeIso (pin high) = refl

abstract
  mode-finite : isFinSet Mode
  mode-finite = EquivPresIsFinSet (isoToEquiv (invIso modeIso)) isFinSetFinData

  line-finite : (N : ℕ) → isFinSet (LineCell N)
  line-finite N = isFinSet⊎ (F.Fin (suc N) , isFinSetFinData)
    (F.Fin N , isFinSetFinData)

  grid-finite : (N n : ℕ) → isFinSet (Cell N n)
  grid-finite N n = EquivPresIsFinSet (V.FinVec≃Vec n)
    (isFinSetΠ (F.Fin n , isFinSetFinData) (λ _ → LineCell N , line-finite N))

  pair-grid-finite : (N n : ℕ) → isFinSet (Cell N n × Cell N n)
  pair-grid-finite N n = isFinSet× (Cell N n , grid-finite N n)
    (Cell N n , grid-finite N n)

  rectangle-finite : (n : ℕ) → isFinSet (Rectangle n)
  rectangle-finite n = isFinSetΠ (F.Fin n , isFinSetFinData)
    (λ _ → Mode , mode-finite)

  table-finite : (N n : ℕ) → isFinSet ((Cell N n × Cell N n) → Rectangle n)
  table-finite N n = isFinSetΠ (_ , pair-grid-finite N n)
    (λ _ → Rectangle n , rectangle-finite n)
