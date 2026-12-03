{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.GeometricRelativeExactness where

-- Image/kernel exactness for the canonical degree-shifted boundary at
-- the homotopy of the fiber. No characteristic assumption is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection; boundary)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
open import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift using (one)
import HopfInvariantOne.Geometry.FiberSequence as FS
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.CanonicalLoopLES as Canonical

module Construction {ℓ} {A B : Pointed ℓ} (f : A →∙ B) (hom : isHomogeneous (fiber∙ f)) where
  e = FS.FiberSequence.fiber-loop-equiv f
  g = ≃∙map (invEquiv∙ e)
  square : projection (projection f) ∘∙ g ≡ boundary f
  square = →∙Homogeneous≡ hom refl
  module At (n : ℕ) where
    module S = LES.Sequence f n using (boundary; module L)
    module C = Canonical.Sequence (projection f) n using (kernel-forward)
    a = πIso (invEquiv∙ e) (suc n)
    abstract
      kernel-projection : (x : πAb n (fiber∙ f) .fst) → isInKer S.L.projection x → isInIm S.boundary x
      kernel-projection x killed = PT.map
        (λ { (z , equal) → one n B .fst .fst (invEq (a .fst) z) ,
          cong (πAbMap n (boundary f) .fst) (retEq (one n B .fst) _)
          ∙ cong (λ u → πAbMap n u .fst (invEq (a .fst) z)) (sym square)
          ∙ map-compose n (projection (projection f)) g (invEq (a .fst) z)
          ∙ cong (πAbMap n (projection (projection f)) .fst) (secEq (a .fst) z) ∙ equal })
        (C.kernel-forward x killed)
