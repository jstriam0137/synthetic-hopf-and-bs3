{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeRealAxis where

-- The real projective line has one nonzero degree-two class, Sq¹ι.
-- Squaring this class again gives the signal for both high marks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ∙; 0ₕ; coHom≅coHomRed)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SuspendedProjectiveClass using (K)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Basis

open IsGroupHom using (pres1)

open import Cubical.Data.Nat using (module PlusBis)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (⌣-1ₕDep)
import Cubical.Cohomology.EilenbergMacLane.Base
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring

import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Relation.Nullary using (¬_)
open import AdamsTerms using (H)

base = K 1
t : base →∙ K 1
t = idfun∙ base
X = ∣ t ∣₂

χ : AbGroupHom (H base 4) Scalars
χ = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (coHom≅coHomRed 3 ℤ/2 base)))
  (GroupEquiv→GroupHom (compGroupEquiv (GroupIso→GroupEquiv (Ring.HⁿRP∞≅ℤ/2 4)) Bits.binary))

private
  abstract
    fundamental : RP.gen 1 ≡ ∣ (λ x → x) ∣₂
    fundamental = sym (subst (λ q → snd q ≡ RP.gen (fst q)) identifies refl)
      where
      identifies : Path (Σ[ n ∈ ℕ ] coHom n ℤ/2 RP.X) (1 , RP.gen 1) (1 , ∣ (λ x → x) ∣₂)
      identifies = sym (ΣPathP (Ring.+'-suc₁ 0 , subst-filler RP.C.H (Ring.+'-suc₁ 0) _))
        ∙ ΣPathP (sym (PlusBis.+'-comm 0 1) , ⌣-1ₕDep {G'' = ℤ/2Ring} {A = RP.X} 1 ∣ (λ x → x) ∣₂)

    first : RP.C.SqH⁺ 1 1 ∣ (λ x → x) ∣₂ ≡ RP.gen 2
    first = cong (RP.C.SqH⁺ 1 1) (sym fundamental) ∙ RP.C.SqH⁺-top 1 (RP.gen 1)
      ∙ RP.cup 1 1 true true

    fourth : RP.C.SqH⁺ 2 2 (RP.C.SqH⁺ 1 1 ∣ (λ x → x) ∣₂) ≡ RP.gen 4
    fourth = cong (RP.C.SqH⁺ 2 2) first ∙ RP.C.SqH⁺-top 2 (RP.gen 2) ∙ RP.cup 2 2 true true

    same : (b : Bool) → ¬ (RP.bit 2 b ≡ 0ₕ 2) → RP.bit 2 b ≡ RP.gen 2
    same false n = Empty.rec (n refl)
    same true n = refl

    classify : (z : RP.C.H 2) → ¬ (z ≡ 0ₕ 2) → z ≡ RP.gen 2
    classify z h = sym (secEq e z) ∙ same (invEq e z) (λ v → h (sym (secEq e z) ∙ v))
      where
      e : Bool Cubical.Foundations.Equiv.≃ RP.C.H 2
      e = RP.bit 2 , Basis.basis 2

abstract
  signal : fst χ (SqRed⁺ 2 2 (SqRed⁺ 1 1 X)) ≡ true
  signal = cong (fst (Basis.coordinate 4)) fourth ∙ Basis.reads 4 true

  nonzero : (z : fst (H base 2)) → ¬ (z ≡ 0ₕ∙ 2) → z ≡ SqRed⁺ 1 1 X
  nonzero z h = sym (secEq (fst e) z) ∙ cong (fst (fst e)) (classify (invEq (fst e) z) gap ∙ sym first)
    ∙ secEq (fst e) (SqRed⁺ 1 1 X)
    where
    e : Cubical.Algebra.AbGroup.Base.AbGroupEquiv (Cubical.Cohomology.EilenbergMacLane.Base.coHomGr 2 ℤ/2 RP.X) (H base 2)
    e = coHom≅coHomRed 1 ℤ/2 base
    gap : ¬ (invEq (fst e) z ≡ 0ₕ 2)
    gap p = h (sym (secEq (fst e) z) ∙ cong (fst (fst e)) p ∙ pres1 (snd e))
