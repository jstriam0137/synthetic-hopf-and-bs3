{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReductionCupTwo where

-- Compatibility with multiplication by an integral degree-two class.
-- On the sphere, the integral cup is a coefficient equivalence.
-- The corresponding binary cup is nonzero and hence must agree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Gysin using (module g-base; genFunSpace)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; ⌣ₖ∙)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left; mul-zero-right)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Serre.SphereCrossDetection as Detect
import CoefficientShift
import CoefficientNormalization
open ST using (∣_∣₂)

module L = CoefficientNormalization.At 1

module At (k : ℕ) where
  module A = CoefficientNormalization.At (suc k)
  private module B = CoefficientNormalization.At (3 + k) using (K; Z; choose; s)
  q = 2 + k
  m = 2 + q
  open B using (K)

  private
    module C = CoefficientShift.On 2 k ℤ/2 using (shift; shifts)
    module Q = Sphere.Top q using (S; gen; nonzero)
    module D = Detect.At 2 q (typ Q.S) using (reflects-zero)

    e : A.Z ≃∙ (S₊∙ 2 →∙ B.Z ∙)
    fst e = g-base.G 2 q , g-base.isEquivG 2 q
    snd e = →∙Homogeneous≡ (isHomogeneousKn m)
      (funExt λ x → ⌣ₖ-0ₖ 2 q (fst (genFunSpace 2) x))

    binary : A.Z →∙ (S₊∙ 2 →∙ K m ∙)
    fst binary y = (λ x → mul 2 q (fst (Sphere.Top.gen 2) x) (fst A.s y))
      , (cong (λ u → mul 2 q u (fst A.s y)) (snd (Sphere.Top.gen 2)) ∙ mul-zero-left 2 q _)
    snd binary = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} m)
      (funExt λ x → cong (mul 2 q (fst (Sphere.Top.gen 2) x)) (snd A.s) ∙ mul-zero-right 2 q _)

    abstract
      nonzero : ¬ (binary ≡ C.shift e (const∙ _ _))
      nonzero h = Q.nonzero (T.rec (ST.squash₂ _ _)
        (λ path → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} q) path))
        (Iso.fun ST.PathIdTrunc₀Iso (D.reflects-zero ∣ fst Q.gen ∣₂
          (cong ∣_∣₂ (funExt λ { (x , y) i → fst (fst (h i) Tr.∣ y ∣ₕ) x })))))

      sphere : C.shift e B.s ≡ binary
      sphere = B.choose (C.shift e) (C.shifts e) binary nonzero

    left right : typ L.Z → A.Z →∙ K m
    left x = B.s ∘∙ ⌣ₖ∙ 2 q x
    right x = (λ y → mul 2 q (fst L.s x) (fst A.s y))
      , (cong (mul 2 q (fst L.s x)) (snd A.s) ∙ mul-zero-right 2 q _)

    abstract
      same : (x : typ L.Z) → left x ≡ right x
      same = Tr.elim (λ x → isOfHLevelPath 4
        (isOfHLevel→∙EM (suc q) 2 (isOfHLevel→∙EM q 1 A.level)) _ _)
        (λ x → →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} m)
          (funExt λ y i → fst (fst (sphere i) y) x))

  abstract
    reads : (x : typ L.Z) (y : typ A.Z) →
      fst B.s (x ⌣ₖ y) ≡ mul 2 q (fst L.s x) (fst A.s y)
    reads x y i = fst (same x i) y
