{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalReducedBarCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Pull
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀) where
  private module W = Word.At range s k w ample X using (Values; module In)
  module From (values : W.Values) (t : ℕ) (bound : t ≤ w) where
    private
      module V = W.In values t bound using (extension)
      module B = Bar.In range t using (B; boundary; differential; unit-leading; on-unit)
      module P = Pull.At.From range s k w ample X values t bound using (pull; on-word)
      module F = Full.Forms X (suc (k + t)) using (G)
      module L = Forms.At (B.B s) (B.B (suc s)) ℤ/2 using (vanishes)
    abstract
      zero : (f : F.G .fst) (z : B.B (suc s) .fst)
        → B.boundary s .fst z ≡ AbGroupStr.0g (B.B s .snd)
        → f .fst .fst (V.extension .fst (B.differential s .fst (B.unit-leading (suc s) .fst z)))
          ≡ AbGroupStr.0g (ℤ/2 .snd)
      zero f z cycle = sym (P.on-word f _)
        ∙ cong (P.pull .fst f .fst .fst) (B.on-unit s z ∙ cong (_, z) cycle)
        ∙ L.vanishes (P.pull .fst f) z
