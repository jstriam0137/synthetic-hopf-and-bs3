{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeResolutionPresentation where

-- An actual stagewise linear equivalence presents an augmented complex
-- by literal free-module HITs. Differential, augmentation and explicit
-- cycle lifts transport along the inverse maps. The induced genuine
-- linear-Hom cohomology equivalence is constructed on the quotients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.ModuleEquivalences as ME
import HopfInvariantOne.Algebra.FreeResolutionComparison as RC
import HopfInvariantOne.Algebra.ResolutionDualCohomology as DC
import HopfInvariantOne.Algebra.LinearHomGroup as LH

module Construction (R : Ring ℓ-zero) (K : LeftModule R ℓ-zero) (I : ℕ → Type₀)
  (C : RC.AugmentedComplex R K) (split : RC.Splitting C)
  (e : (q : ℕ) → LeftModuleEquiv (RC.FreeTerms.object R I q) (RC.AugmentedComplex.object C q)) where
  private
    module C = RC.AugmentedComplex C
    module S = RC.Splitting split
    module F = RC.FreeTerms R I
    module E (q : ℕ) = ME.Construction R (F.object q) (C.object q) (e q)

  differential : (q : ℕ) → LeftModuleHom (F.object (suc q)) (F.object q)
  differential q = compLeftModuleHom (compLeftModuleHom (E.forward (suc q)) (C.differential q)) (E.backward q)

  augmentation : LeftModuleHom (F.object zero) K
  augmentation = compLeftModuleHom (E.forward zero) C.augmentation

  differential-squared : (q : ℕ) (x : F.object (suc (suc q)) .fst)
    → differential q .fst (differential (suc q) .fst x) ≡ LeftModuleStr.0m (F.object q .snd)
  differential-squared q x = cong (λ y → E.backward q .fst (C.differential q .fst y))
      (secEq (e (suc q) .fst) (C.differential (suc q) .fst (E.forward (suc (suc q)) .fst x)))
    ∙ cong (E.backward q .fst) (C.differential-squared q (E.forward (suc (suc q)) .fst x))
    ∙ IsLeftModuleHom.pres0 (E.backward q .snd)

  augmentation-differential : (x : F.object 1 .fst)
    → augmentation .fst (differential zero .fst x) ≡ LeftModuleStr.0m (K .snd)
  augmentation-differential x = cong (C.augmentation .fst)
      (secEq (e zero .fst) (C.differential zero .fst (E.forward 1 .fst x)))
    ∙ C.augmentation-differential (E.forward 1 .fst x)

  free-complex : RC.FreeComplex R K I
  free-complex .RC.FreeComplex.differential = differential
  free-complex .RC.FreeComplex.augmentation = augmentation
  free-complex .RC.FreeComplex.differential-squared = differential-squared
  free-complex .RC.FreeComplex.augmentation-differential = augmentation-differential

  complex : RC.AugmentedComplex R K
  complex = RC.asComplex free-complex

  private
    image-cycle : (q : ℕ) (x : F.object q .fst) → RC.Closed.Cycle complex q x
      → RC.Closed.Cycle C q (E.forward q .fst x)
    image-cycle zero x closed = closed
    image-cycle (suc q) x closed = sym (secEq (e q .fst) (C.differential q .fst (E.forward (suc q) .fst x)))
      ∙ cong (E.forward q .fst) closed ∙ IsLeftModuleHom.pres0 (E.forward q .snd)

  splitting : RC.Splitting complex
  splitting .RC.Splitting.choose-zero x = E.backward zero .fst (S.choose-zero x)
  splitting .RC.Splitting.covers-zero x = cong (C.augmentation .fst) (secEq (e zero .fst) (S.choose-zero x))
    ∙ S.covers-zero x
  splitting .RC.Splitting.choose-cycle q x closed = E.backward (suc q) .fst
    (S.choose-cycle q (E.forward q .fst x) (image-cycle q x closed))
  splitting .RC.Splitting.covers-cycle q x closed = cong (λ y → E.backward q .fst (C.differential q .fst y))
      (secEq (e (suc q) .fst) (S.choose-cycle q (E.forward q .fst x) (image-cycle q x closed)))
    ∙ cong (E.backward q .fst) (S.covers-cycle q (E.forward q .fst x) (image-cycle q x closed))
    ∙ retEq (e q .fst) x

  forward : RC.ChainMap complex C
  forward .RC.ChainMap.map = E.forward
  forward .RC.ChainMap.augmentation-square x = refl
  forward .RC.ChainMap.differential-square q x =
    sym (secEq (e q .fst) (C.differential q .fst (E.forward (suc q) .fst x)))

  backward : RC.ChainMap C complex
  backward .RC.ChainMap.map = E.backward
  backward .RC.ChainMap.augmentation-square x = cong (C.augmentation .fst) (secEq (e zero .fst) x)
  backward .RC.ChainMap.differential-square q x =
    cong (λ y → E.backward q .fst (C.differential q .fst y)) (secEq (e (suc q) .fst) x)

  module Dual (M : LeftModule R ℓ-zero) where
    private
      module Given = DC.Construction R K M C
      module Free = DC.Construction R K M complex
      module ToFree = DC.Map R K M forward
      module ToGiven = DC.Map R K M backward

    toFree : (q : ℕ) → AbGroupHom (Given.Cohomology q) (Free.Cohomology q)
    toFree = ToFree.onCohomology
    toGiven : (q : ℕ) → AbGroupHom (Free.Cohomology q) (Given.Cohomology q)
    toGiven = ToGiven.onCohomology

    toGiven-toFree : (q : ℕ) (x : Given.Cohomology q .fst)
      → toGiven q .fst (toFree q .fst x) ≡ x
    toGiven-toFree q = SQ.elimProp (λ _ → Given.Homology.Hg.is-set q _ _)
      (λ x → cong (Given.Homology.class q)
        (Given.Homology.cycle≡ q (LH.Construction.hom-path R (C.object (suc q)) M
          (funExt λ y → cong (x .fst .fst) (secEq (e (suc q) .fst) y)))))

    toFree-toGiven : (q : ℕ) (x : Free.Cohomology q .fst)
      → toFree q .fst (toGiven q .fst x) ≡ x
    toFree-toGiven q = SQ.elimProp (λ _ → Free.Homology.Hg.is-set q _ _)
      (λ x → cong (Free.Homology.class q)
        (Free.Homology.cycle≡ q (LH.Construction.hom-path R (F.object (suc q)) M
          (funExt λ y → cong (x .fst .fst) (retEq (e (suc q) .fst) y)))))

    equivalence : (q : ℕ) → AbGroupEquiv (Given.Cohomology q) (Free.Cohomology q)
    equivalence q .fst = isoToEquiv (iso (toFree q .fst) (toGiven q .fst) (toFree-toGiven q) (toGiven-toFree q))
    equivalence q .snd = toFree q .snd
