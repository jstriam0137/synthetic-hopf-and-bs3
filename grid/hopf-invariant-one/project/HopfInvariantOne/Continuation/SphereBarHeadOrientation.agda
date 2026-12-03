{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphereBarHeadOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Bool using (true; false; true≢false)
import Cubical.Data.Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Point
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Grade
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Head

module At (range : Grading.Cutoffs) (n : ℕ) where
  private
    c = Head.At.generator range
    module B = Grading.In.At range 0 0
    module A = Point.Construction B.P.Profile Scalars
    nonzero : c ≡ AbGroupStr.0g (B.Bar .snd) → Cubical.Data.Empty.⊥
    nonzero e = true≢false (cong (A.sum .fst) e ∙ IsGroupHom.pres1 (A.sum .snd))
    line = Grade.At.equivalence range n 0
    module T = Sphere.Top (suc n)
    X = S₊∙ (suc n)
    group : ℕ → AbGroup ℓ-zero
    group d = Cubical.Cohomology.EilenbergMacLane.Base.coHomRedGr d ℤ/2 X
    nz : (d d′ : ℕ) (p : d ≡ d′) (x : group d .fst) →
      (x ≡ AbGroupStr.0g (group d .snd) → Cubical.Data.Empty.⊥) →
      subst (λ q → group q .fst) p x ≡ AbGroupStr.0g (group d′ .snd) → Cubical.Data.Empty.⊥
    nz d d′ = J (λ d′ p → (x : group d .fst) → (x ≡ AbGroupStr.0g (group d .snd) → Cubical.Data.Empty.⊥) →
      subst (λ q → group q .fst) p x ≡ AbGroupStr.0g (group d′ .snd) → Cubical.Data.Empty.⊥)
      (λ x notzero eq → notzero (sym (substRefl {B = λ q → group q .fst} x) ∙ eq))
  grade = cong suc (+-zero n)
  oriented : subst (λ d → coHomRed d ℤ/2 X) grade (line .fst .fst c) ≡ T.generator
  oriented = T.nonzero→generator _ (nz _ _ grade _ (λ e → nonzero
    (isoFunInjective (equivToIso (line .fst)) _ _ (e ∙ sym (IsGroupHom.pres1 (line .snd))))))
