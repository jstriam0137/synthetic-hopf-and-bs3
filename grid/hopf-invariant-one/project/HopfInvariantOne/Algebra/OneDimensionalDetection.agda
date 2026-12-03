{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.OneDimensionalDetection where

-- If an actual group injects into F₂ and has a nonzero designated
-- element, then it is F₂, and that precise element is the generator.
-- A zero incoming map identifies genuine quotient homology with cycles.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Comparison.Homology as HC

module Boolean {G : AbGroup ℓ-zero} (f : AbGroupHom G AC.Scalars) (inject : isInjective f)
  (h : G .fst) (nonzero : h ≡ AbGroupStr.0g (G .snd) → ⊥) where
  private module A = AbGroupStr (G .snd)
  detected : f .fst h ≡ true
  detected = cases (f .fst h) refl
    where
    cases : (v : Bool) → f .fst h ≡ v → v ≡ true
    cases false eq = Empty.rec (nonzero (inject h eq))
    cases true eq = refl

  choose : Bool → G .fst
  choose false = A.0g
  choose true = h
  section : (v : Bool) → f .fst (choose v) ≡ v
  section false = IsGroupHom.pres1 (f .snd)
  section true = detected
  classify : (x : G .fst) → choose (f .fst x) ≡ x
  classify x = isInjective→isMono f inject (section (f .fst x))

  equivalence : AbGroupEquiv G AC.Scalars
  equivalence .fst = isoToEquiv (iso (f .fst) choose section classify)
  equivalence .snd = f .snd

  generator : invEq (equivalence .fst) true ≡ h
  generator = cong (invEq (equivalence .fst)) (sym detected) ∙ retEq (equivalence .fst) h

module NoBoundaries {ℓ : Level} (C : HC.ShortComplex ℓ)
  (no-boundaries : (x : HC.ShortComplex.Incoming C .fst) →
    HC.ShortComplex.incoming C .fst x ≡ AbGroupStr.0g (HC.ShortComplex.Middle C .snd)) where
  private module H = HC.Construction C
  faithful : isInjective H.classHom
  faithful z eq = PT.rec (H.Zg.is-set _ _) (λ { (x , p) → sym p ∙ H.cycle≡ (no-boundaries x) })
    (H.class-zero→image z eq)
  equivalence : AbGroupEquiv H.Cycles H.Homology
  equivalence = BijectionIsoToGroupEquiv (bijIso H.classHom faithful H.class-surjective)
  on-cycle : (z : H.Cycles .fst) → equivalence .fst .fst z ≡ H.class z
  on-cycle z = refl
