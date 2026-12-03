{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinSubsetHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
import HopfInvariantOne.Algebra.FiniteCochainCoordinates as Coordinates
import HopfInvariantOne.Geometry.ColoredJoinSubsetDifferential as Rows
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Sum
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as Layers
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (adjoin-map)
import HopfInvariantOne.Geometry.FiniteFiltrationLayerBound as LES

module Row (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module D = Rows.At B b₀ m s t using (module S; module U; module G; formula)
  Coeff = ΠAbGroup {X = Subset m (suc s)} (λ _ → D.S.S.A)
  Next = ΠAbGroup {X = Subset m (suc (suc s))} (λ _ → D.U.S.A)
  matrix : Coeff .fst → Next .fst
  matrix f a = Sum.Sum.total D.U.S.A (suc (suc s)) (λ i → coHomFun t (D.U.S.J.P.A.face i) (f (Ord.drop-vertex a i)))
  reads : ∀ x → D.U.coordinates .fst .fst (D.G.differential .fst x) ≡ matrix (D.S.coordinates .fst .fst x)
  reads x = funExt (D.formula x)

-- This source is the ordinary cofiber short complex of the finite
-- filtration rank bound. Its target differential is literally the
-- ascending subset matrix of loop-parameter pullbacks.
module At (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module S = Row B b₀ m s t
  module M = Row B b₀ m (suc s) t
  private module L (q : ℕ) = Layers.At B b₀ m q using (advance)
  module Source = LES.Layer ℤ/2 (s + t) (adjoin-map (L.advance s)) (adjoin-map (L.advance (suc s)))
    (adjoin-map (L.advance (suc (suc s)))) using (complex; module C)
  module Coordinate = Coordinates.At Source.complex S.Coeff M.Coeff M.Next
    S.D.S.coordinates M.D.S.coordinates M.D.U.coordinates S.matrix M.matrix S.reads M.reads
    using (complex; equivalence; on-class; module After)
  open Coordinate public
