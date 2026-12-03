{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorIncidentBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (suspFun∙)
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.SmashExteriorBoundaryTransport as Outer
import HopfInvariantOne.Geometry.SmashExteriorBoundaryInitial as Initial
import HopfInvariantOne.Geometry.SmashExteriorBoundarySuccessor as Successor

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  module K (n i j : ℕ) = Outer.At F G f g n i j using (module L; q)
  module B (n i j : ℕ) = Cells.At.Vertex F G f g n i j (Edge.firstSlot n) (left tt) using (attach; module B)

  boundary : (n i j : ℕ) →
    Σ[ e ∈ (cofib∙ (B.attach n i j .fst) ≃∙ K.L.P.Target n i j) ]
      (B.B.projected n i j ≡ suspFun∙ (K.q n i j .fst) ∘∙ (K.L.P.right-boundary n i j ∘∙ ≃∙map e))
  boundary zero i j = Initial.At.source F G f g i j .fst , Initial.At.boundary F G f g i j
  boundary (suc n) i j = Successor.At.source F G f g n i j .fst , Successor.At.boundary F G f g n i j
