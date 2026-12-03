{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsLayerExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CofiberCohomologyExact as E
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC

module Pair {X₂ X₁ X₀ : Pointed₀} (last : X₂ →∙ X₁) (previous : X₁ →∙ X₀) (d : ℕ)
  (current-kill : (x : coHomRed d ℤ/2 X₁) → coHomFun∙ d last x ≡ 0ₕ∙ d) where
  private
    module L = LES.Sequence previous ℤ/2 d using (module C; module E⁺; connecting; kernel-quotient-image-connecting)
    module C = E.Exact last ℤ/2 d using (zero-restriction-surjective-quotient)
  module D = LC.Differential last previous ℤ/2 d using (differential)
  augmentation-exact : (z : coHomRed (suc d) ℤ/2 L.C.Cofiber)
    → isInKer L.E⁺.quotient-pullback z → isInIm D.differential z
  augmentation-exact z ker = PT.rec PT.squash₁ (λ { (y , p) → PT.map
    (λ { (a , q) → a , cong (L.connecting .fst) q ∙ p }) (C.zero-restriction-surjective-quotient current-kill y) })
    (L.kernel-quotient-image-connecting z ker)

module Triple {X₃ X₂ X₁ X₀ : Pointed₀} (last : X₃ →∙ X₂) (middle : X₂ →∙ X₁) (first : X₁ →∙ X₀)
  (d : ℕ) (last-kill : (x : coHomRed d ℤ/2 X₂) → coHomFun∙ d last x ≡ 0ₕ∙ d)
  (first-kill : (x : coHomRed (suc d) ℤ/2 X₀) → coHomFun∙ (suc d) first x ≡ 0ₕ∙ (suc d)) where
  module P = Pair last middle d last-kill using (augmentation-exact; module D)
  module C = LES.Sequence first ℤ/2 (suc d) using (connecting-injective-if-restriction-zero)
  module D = LC.Consecutive last middle first ℤ/2 d using (module First; module Next; differential-square-zero)
  kernel-to-image : (z : coHomRed (suc d) ℤ/2 D.First.Q.Cofiber)
    → isInKer D.Next.differential z → isInIm D.First.differential z
  kernel-to-image z ker = P.augmentation-exact z (C.connecting-injective-if-restriction-zero first-kill _ ker)
  image-to-kernel : (z : coHomRed (suc d) ℤ/2 D.First.Q.Cofiber)
    → isInIm D.First.differential z → isInKer D.Next.differential z
  image-to-kernel z = PT.rec (Cubical.Algebra.AbGroup.Base.AbGroupStr.is-set (Cubical.Cohomology.EilenbergMacLane.Base.coHomRedGr _ ℤ/2 _ .snd) _ _)
    λ { (x , eq) → sym (cong (D.Next.differential .fst) eq) ∙ D.differential-square-zero x }
