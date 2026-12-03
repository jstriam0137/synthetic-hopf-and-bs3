{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalCupSlantRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Product
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Ev
import HopfInvariantOne.Continuation.SphericalCupTest as Cup
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

module At (Q Z : Pointed₀) (i q : ℕ) (e : Z ≃∙ (S₊∙ (2 + i) ⋀∙ Q)) (y : S₊∙ q →∙ Q)
  (o : S₊∙ ((2 + i) + q) ≃∙ (S₊∙ (2 + i) ⋀∙ S₊∙ q)) where
  private
    p = 2 + i
    d = p + q
    S = S₊∙ p
    T = S₊∙ q
    m : S₊∙ d →∙ S ⋀∙ T
    m = ≃∙map o
    inc : S ⋀∙ T →∙ S ⋀∙ Q
    inc = idfun∙ S ⋀→∙ y
    back : S ⋀∙ Q →∙ Z
    back = ≃∙map (invEquiv∙ e)
    module P = Exact.Functor ℤ/2 d
    module F = Gen.Top p
    module G = Gen.Top q
    module K = Gen.Top d
    module E = Product.At.Oriented p q o
    module U = Cup.At.Along Q Z i q e y o
    module B = Slant.At.Along S p q y
    module R = RingStr (ℤ/2Ring .snd)
    pull : {X Y : Pointed₀} → X →∙ Y → coHomRed d ℤ/2 Y → coHomRed d ℤ/2 X
    pull = coHomFun∙ {G = ℤ/2} d
  abstract
    scalar : (z : coHomRed d ℤ/2 Z) → U.form .fst .fst z ≡ F.read (B.slant (pull back z))
    scalar z = Ev.At.evaluate (i + q) (back ∘∙ (inc ∘∙ m)) z
      ∙ cong K.read (sym (P.compose (inc ∘∙ m) back z) ∙ sym (P.compose m inc v))
      ∙ cong E.read (B.normalized v) ∙ E.product (B.slant v) G.generator
      ∙ cong (F.read (B.slant v) R.·_) G.read-one ∙ R.·IdR (F.read (B.slant v))
      where
      v : coHomRed d ℤ/2 (S ⋀∙ Q)
      v = pull back z
