{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseSphericalChainMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.LayerDifferentialCompatibility as Arrow
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseCartesianHeadSlant as Head
import HopfInvariantOne.Continuation.StaircaseSlantReindex as All

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (a q : ℕ) where
  private module S = Slot.At F G f g using (CF; CG; slant; layer)
  private module L = Layers.At F G f g using (module L)
  private
    d = suc a
    m = d + q
    vstep = L.L.V.step
    right-arrow = Arrow.Differential.layer-differential (g 2) (g 1)
  module Along (v : S₊∙ q →∙ S.CG 1) (cycle : right-arrow ∘∙ v ≡ const∙ _ _) where
    private module R = All.At.Along F G f g a q v using (commutes)
    private module H (i : ℕ) = Head.At.Along F G f g d q 0 i 0 v cycle using (computes)
    module Source (p : ℕ) = Complex.Differential (vstep (suc (suc p)) 0 0) (vstep (suc p) 0 0) ℤ/2 m using (differential)
    module Target (p : ℕ) = Complex.Differential (f (suc p)) (f p) ℤ/2 d using (differential)
    abstract
      commutes : (p : ℕ) (z : coHomRed m ℤ/2 (S.layer (suc (suc p)) 0 0)) →
        S.slant p (suc d) q v .fst (Source.differential p .fst z) ≡
          Target.differential p .fst (S.slant (suc p) d q v .fst z)
      commutes = R.commutes H.computes
