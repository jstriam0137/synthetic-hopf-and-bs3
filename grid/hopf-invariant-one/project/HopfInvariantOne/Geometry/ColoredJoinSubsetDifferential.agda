{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinSubsetDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
import HopfInvariantOne.Geometry.ColoredJoinAscendingFacets as Order
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Matrix
import HopfInvariantOne.Geometry.ColoredJoinRadialLoopLayer as Layer
import HopfInvariantOne.Geometry.ColoredJoinLayerDifferential as Geo
import HopfInvariantOne.Geometry.ColoredJoinBarDifferential as Bar

module Level (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module S = Layer.At B b₀ m s t using (A; Y; coordinates; module J)
  coordinates : AbGroupEquiv S.Y (ΠAbGroup {X = Subset m (suc s)} (λ _ → S.A))
  coordinates = compGroupEquiv S.coordinates (Order.Rows.reindex m s S.A)

module At (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module S = Level B b₀ m s t
  module U = Level B b₀ m (suc s) t
  module G = Geo.At B b₀ m s (s + t) ℤ/2 using (differential)
  module O = Order.Rows m s
  abstract
    formula : ∀ x a → U.coordinates .fst .fst (G.differential .fst x) a ≡
      Matrix.Sum.total U.S.A (suc (suc s)) (λ i → coHomFun t (U.S.J.P.A.face i)
        (S.coordinates .fst .fst x (Ord.drop-vertex a i)))
    formula x a = funExt⁻ (Bar.At.formula B b₀ m s t x) (O.U.inv a)
      ∙ O.matrix S.S.A U.S.A (S.S.coordinates .fst .fst x) (λ i → coHomFun t (U.S.J.P.A.face i)) a
