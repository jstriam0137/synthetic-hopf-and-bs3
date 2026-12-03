{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32FiniteBound where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.SumFin.Base using (Fin)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using (List; _∷_; []; length)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors using (isFinSet→)
open import Cubical.Data.FinSet.Cardinality using (card→)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as Existing
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index
open import HopfInvariantOne.Algebra.FiniteEmbeddingSaturation using (saturate)

words : List Index
words = w9-4-2-1 ∷ w10-4-2 ∷ w10-5-1 ∷ w11-4-1 ∷ w11-5 ∷ w12-3-1 ∷ w12-4 ∷ w13-2-1 ∷ w13-3 ∷ w14-2 ∷ w15-1 ∷ w16 ∷ []
selected : (ws : List Index) → (Fin (length ws) → Bool) → List Index
selected [] mask = []
selected (w ∷ ws) mask with mask (inl tt)
... | true = w ∷ selected ws (λ k → mask (inr k))
... | false = selected ws (λ k → mask (inr k))
private
  T : FinSet ℓ-zero
  T = Fin 12 , isFinSetFin
  Bits : FinSet ℓ-zero
  Bits = Bool , isFinSetBool
Masks : FinSet ℓ-zero
Masks = _ , isFinSet→ T Bits
evaluation : Masks .fst → Existing.G .fst
evaluation mask = Existing.Low.read (selected words mask)
size : card Masks ≡ 2 ^ 12
size = card→ T Bits

from-bound : (finite : isFinSet (Existing.G .fst)) → card (_ , finite) ≤ 2 ^ 12
  → (∀ x y → evaluation x ≡ evaluation y → x ≡ y) → Existing.Low.Covers
from-bound finite upper independent x = PT.map (λ { (mask , proof) → selected words mask , proof })
  (saturate Masks (_ , finite) evaluation independent (subst (card (_ , finite) ≤_) (sym size) upper) x)
