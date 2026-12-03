{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseOuterIncident where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLatchingArrow as Latching
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseSharedNormalForm as Form
import HopfInvariantOne.Geometry.SmashStaircaseProjections as Smash

open import HopfInvariantOne.Geometry.StaircaseOuterIncidentRaw public using (module Raw)

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  module S = Smash.Construction F G f g using (module S; selected-equivalence; layer-square; layer-projection)
  module V = Raw S.S.grid n i j using (module L; middle; enter; collapse; factor)
  φ = ≃∙map (S.selected-equivalence (suc n) i j (left tt))
  factor : (z : typ V.L.L) → S.layer-projection (suc n) i j (left tt) .fst (inr (V.L.inclusion .fst z))
    ≡ φ .fst (V.enter (V.collapse z))
  factor z = cong (λ p → p .fst (inr (V.L.inclusion .fst z))) (S.layer-square (suc n) i j (left tt))
    ∙ cong (φ .fst) (V.factor z)
