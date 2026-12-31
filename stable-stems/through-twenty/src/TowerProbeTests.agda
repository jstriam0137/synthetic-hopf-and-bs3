{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProbeTests where

-- The two supplementary tests of the integral degree-47 class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeBase using (module L; B; u)
open import SuspendedProjectiveClass using (K)
import TowerProjectiveRead as Pair

open import TowerProbeRestriction using (sixth)
open import AdamsTerms using (H; module At)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import TowerProbeMeasure as Measure
import SphereReductionDomain
import Cubical.Foundations.HLevels
import IntegralReductionFibre
import ProjectiveOverlap
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import Cubical.HITs.Truncation as Tr

prefix : (k n : ℕ) → AbGroupHom (H B n) Scalars → AbGroupHom (H (L.U k) (k + n)) Scalars
prefix k n χ = compGroupHom (L.down k n) χ

abstract
  evaluate : (k n : ℕ) (u : fst (H B n)) (w : Word) (χ : AbGroupHom (H B (output n w)) Scalars)
    (x : fst (H (L.U k) (k + output n w))) →
    fst (L.A.R.embed k (k + output n w)) x ≡
      L.A.R.Words.evaluate k w (fst (L.A.R.embed k (k + n)) (fst (L.up k n) u)) →
    fst (prefix k (output n w) χ) x ≡ fst χ (At.R.reduced-word B n w u)
  evaluate k n u w χ x q = cong (fst χ) (cong (fst (L.down k (output n w)))
    (L.A.R.faithful k (k + output n w) x _ (q ∙ sym (L.reads-word k n u w)))
      ∙ L.retract k (output n w) (At.R.reduced-word B n w u))

private module First = SphereReductionDomain.At 46 using (Z; s)
private module Second = SphereReductionDomain.At 50 using (Z; s)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)

module Test (X : Pointed₀) (c : fst (H X 47)) where
  Pairing = Σ[ a ∈ (X →∙ First.Z) ] Σ[ b ∈ (X →∙ Second.Z) ]
    (∣ First.s ∘∙ a ∣₂ ≡ c) × (∣ Second.s ∘∙ b ∣₂ ≡ SqRed⁺ 47 4 c)

module FirstTest where
  X = L.U 39
  test = prefix 39 20 Measure.χ
  c = fst (L.up 39 8) ∣ u ∣₂
  open Test X c public using (Pairing)

  abstract
    read84 : fst test (SqRed⁺ 51 8 (SqRed⁺ 47 4 c)) ≡ true
    read84 = evaluate 39 8 ∣ u ∣₂ (8 ∷ 4 ∷ []) Measure.χ (SqRed⁺ 51 8 (SqRed⁺ 47 4 c))
      (L.A.R.word-agrees 39 47 (8 ∷ 4 ∷ []) c) ∙ Measure.left-8-4

    read102 : fst test (SqRed⁺ 49 10 (SqRed⁺ 47 2 c)) ≡ true
    read102 = evaluate 39 8 ∣ u ∣₂ (10 ∷ 2 ∷ []) Measure.χ (SqRed⁺ 49 10 (SqRed⁺ 47 2 c))
      (L.A.R.word-agrees 39 47 (10 ∷ 2 ∷ []) c) ∙ Measure.left-10-2

    read12 : fst test (SqRed⁺ 47 12 c) ≡ false
    read12 = evaluate 39 8 ∣ u ∣₂ (12 ∷ []) Measure.χ (SqRed⁺ 47 12 c)
      (L.A.R.word-agrees 39 47 (12 ∷ []) c) ∙ Measure.left-12

    gap : (x : fst (H X 58)) → x ≡ 0ₕ∙ 58
    gap = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (ProjectiveOverlap.clear 39 9 (K 58) (isConnectedEM 58) (hLevelEM ℤ/2 58) f)
    pair : T.∥ Pairing ∥₁
    pair = ST.elim {B = λ z → T.∥ Test.Pairing X z ∥₁} (λ _ → isProp→isSet T.squash₁)
      (λ f → T.map2 (λ { (a , p) (b , q) → a , b , cong ∣_∣₂ p , cong ∣_∣₂ q })
        (IntegralReductionFibre.At.lift 45 (ProjectiveOverlap.clear 39 4 _ (isConnectedKn 47)
          (Tr.isOfHLevelTrunc _)) f)
        (IntegralReductionFibre.At.lift 49 (ProjectiveOverlap.clear 39 6 _ (isConnectedKn 51)
          (Tr.isOfHLevelTrunc _)) (Sq⁺∙ 47 4 ∘∙ f))) c

module SecondTest where
  X = L.U 35
  test = prefix 35 24 Measure.ψ
  c = fst (L.up 35 12) ∣ sixth ∣₂
  open Test X c public using (Pairing)

  abstract
    read84 : fst test (SqRed⁺ 51 8 (SqRed⁺ 47 4 c)) ≡ false
    read84 = evaluate 35 12 ∣ sixth ∣₂ (8 ∷ 4 ∷ []) Measure.ψ (SqRed⁺ 51 8 (SqRed⁺ 47 4 c))
      (L.A.R.word-agrees 35 47 (8 ∷ 4 ∷ []) c) ∙ Measure.single-8-4

    read102 : fst test (SqRed⁺ 49 10 (SqRed⁺ 47 2 c)) ≡ false
    read102 = evaluate 35 12 ∣ sixth ∣₂ (10 ∷ 2 ∷ []) Measure.ψ (SqRed⁺ 49 10 (SqRed⁺ 47 2 c))
      (L.A.R.word-agrees 35 47 (10 ∷ 2 ∷ []) c) ∙ Measure.single-10-2

    read12 : fst test (SqRed⁺ 47 12 c) ≡ true
    read12 = evaluate 35 12 ∣ sixth ∣₂ (12 ∷ []) Measure.ψ (SqRed⁺ 47 12 c)
      (L.A.R.word-agrees 35 47 (12 ∷ []) c) ∙ Measure.single-12

    gap : (x : fst (H X 58)) → x ≡ 0ₕ∙ 58
    gap = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (ProjectiveOverlap.clear 35 11 (K 58) (isConnectedEM 58) (hLevelEM ℤ/2 58) f)
    pair : T.∥ Pairing ∥₁
    pair = ST.elim {B = λ z → T.∥ Test.Pairing X z ∥₁} (λ _ → isProp→isSet T.squash₁)
      (λ f → T.map2 (λ { (a , p) (b , q) → a , b , cong ∣_∣₂ p , cong ∣_∣₂ q })
        (IntegralReductionFibre.At.lift 45 (ProjectiveOverlap.clear 35 6 _ (isConnectedKn 47)
          (Tr.isOfHLevelTrunc _)) f)
        (IntegralReductionFibre.At.lift 49 (ProjectiveOverlap.clear 35 8 _ (isConnectedKn 51)
          (Tr.isOfHLevelTrunc _)) (Sq⁺∙ 47 4 ∘∙ f))) c
