{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BarRowBoundIrrelevance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar

module At (range : Grading.Cutoffs) (s k w : ℕ) {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) where
  private
    module L (b : w ≤ suc k) = Word.At range s (suc k) w b (PointedArrow.Cofiber g)
    module U (a : w ≤ k) = Word.At range (suc s) k w a (PointedArrow.Cofiber f)
    module B (r : ℕ) = Bar.In range r
    module D (r : ℕ) = Geo.Differential f g ℤ/2 (suc (k + r))
  module With (a : w ≤ k) (b : w ≤ suc k) (l : L.Values b) (v : U.Values a) where
    Law : w ≤ k → w ≤ suc k → Type₀
    Law aa bb = (r : ℕ) (j : r ≤ w) (z : B.free-leading r (suc s) .fst) →
      D.differential r .fst (U.In.extension aa v r j .fst z) ≡ L.In.extension bb l r j .fst (B.differential r s .fst z)
    change : (aa : w ≤ k) (bb : w ≤ suc k) → Law a b → Law aa bb
    change aa bb = subst2 Law (isProp≤ a aa) (isProp≤ b bb)
