{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarSphereAugmentationGrade where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; inj-m+; injSuc; snotz; znots; isSetℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (inr)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Sum
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere

module At (range : Graded.Cutoffs) (n : ℕ) where
  private module B (r : ℕ) = Graded.In.At range 0 r using (Bar; module P; module Sum)
  target : ℕ → AbGroup ℓ-zero
  target r = coHomRedGr (suc (n + r)) ℤ/2 (S₊∙ (suc n))
  private module I (r : ℕ) = Sum.Construction (B.P.Profile r) Scalars
  private
    point : isContr (B.P.Profile 0)
    point .fst = (λ ()) , refl
    point .snd (f , eq) = Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ ())
    module EmptyWord = I.Point 0 point
    rank : AbGroupEquiv (target 0) Scalars
    rank = compGroupEquiv (invGroupEquiv (coHom≅coHomRed (n + 0) ℤ/2 (S₊∙ (suc n))))
      (compGroupEquiv (Hⁿ[Sᵐ,G]Full ℤ/2 (suc (n + 0)) n .fst (inr (cong suc (+-zero n)))) binary)
    off-bar : (r : ℕ) → isContr (B.Bar (suc r) .fst)
    off-bar r = I.empty-support (suc r) (λ q → znots (q .snd))
    off-sphere : (r : ℕ) (x : target (suc r) .fst) → x ≡ AbGroupStr.0g (target (suc r) .snd)
    off-sphere r = Sphere.Initial.other-degree n (n + suc r)
      (λ p → snotz (inj-m+ {m = n} (injSuc p ∙ sym (+-zero n))))
  equivalence : (r : ℕ) → AbGroupEquiv (B.Bar r) (target r)
  equivalence zero = compGroupEquiv (invGroupEquiv EmptyWord.equiv) (invGroupEquiv rank)
  equivalence (suc r) .fst = isoToEquiv (iso (λ _ → AbGroupStr.0g (target (suc r) .snd))
    (λ _ → AbGroupStr.0g (B.Bar (suc r) .snd)) (λ y → sym (off-sphere r y))
    (λ x → isContr→isProp (off-bar r) _ x))
  equivalence (suc r) .snd = trivGroupHom .snd
  unit-value : equivalence 0 .fst .fst (B.Sum.basis 0 (point .fst) .fst true) ≡ invEq (rank .fst) true
  unit-value = cong (invEq (rank .fst)) (retEq (EmptyWord.equiv .fst) true)
