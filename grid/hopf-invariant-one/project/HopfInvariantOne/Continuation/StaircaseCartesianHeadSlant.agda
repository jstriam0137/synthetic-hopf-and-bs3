{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseCartesianHeadSlant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.CartesianSphericalCellDifferential as Cell
import HopfInvariantOne.Continuation.CartesianRightLayerArrow as Arrow
import HopfInvariantOne.Continuation.SphericalSlantHom as Slant
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseCartesianHeadDifferential as Head

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (p q n i j : ℕ) where
  private
    r = suc (n + j)
    m = suc n
    d = p + q
    module S = Slot.At F G f g
    module L = Layers.At F G f g
    module D = Complex.Differential (L.L.V.step (suc m) i j) (L.L.V.step m i j) ℤ/2 d
    module F′ = Complex.Differential (f (suc i)) (f i) ℤ/2 p
    module H = Head.At F G f g d n i j
    module A = AbGroupStr (coHomRedGr (suc p) ℤ/2 (S.CF i) .snd)
    incoming = Arrow.At.differential (f i .fst) (g (suc r) .fst) (g r .fst)
  module Along (v : S₊∙ q →∙ S.CG r) (cycle : incoming ∘∙ v ≡ const∙ _ _) where
    private
      module C = Cell.At (f i) (g r) p q v
      module R = C.OnRight (g (suc r)) cycle
      module T = C.OnLeft (f (suc i))
      rd = Slant.At.read (S.CF i) (suc p) q
      target = Slant.At.along (S.CF i) (suc p) q v
      source = Slant.At.along (S.CF (suc i)) p q v
    abstract
      computes : (z : coHomRed d ℤ/2 (S.layer (suc m) i j)) →
        target .fst (coHomFun∙ (suc d) (S.raw 0 m i j) (D.differential .fst z)) ≡
        F′.differential .fst (source .fst (coHomFun∙ d (S.raw 1 m i j) z))
      computes z = cong (target .fst) (H.computes z) ∙ IsGroupHom.pres· (target .snd) _ _
        ∙ cong₂ A._+_ (cong (rd .fst) (R.restriction-zero right) ∙ IsGroupHom.pres1 (rd .snd))
            (T.slant-differential left) ∙ A.+IdL _
        where
        right : coHomRed d ℤ/2 (S.CF i ⋀∙ S.CG (suc r))
        right = coHomFun∙ d (S.raw 0 (suc m) i j) z
        left : coHomRed d ℤ/2 (S.CF (suc i) ⋀∙ S.CG r)
        left = coHomFun∙ d (S.raw 1 m i j) z
