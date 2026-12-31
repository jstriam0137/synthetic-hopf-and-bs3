{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43ProjectiveTest where

-- The letter AB on the 48-fold suspension of two complex lines.
-- Read the coefficient of A²B⁴ after applying Sq². This gives
-- one on Sq⁴ Sq² AB, zero on Sq⁶ AB, and kills every Sq² image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import PointwiseAdem using (E; add)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomHom; 0ₕ∙; coHom≅coHomRed)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeBase using (module I; module L; B)
open import SuspendedProjectiveClass using (K)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Basis
import TowerProjectiveRead as Pair
open IsGroupHom using (pres1)

import HopfInvariantOne.Geometry.ProjectiveMonomialCartan
import BinaryBockstein

private module β = BinaryBockstein.At 0 using (nonzero; β)
open import TowerProbeRestriction using (line; lines)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left)
open import HopfInvariantOne.Geometry.ProjectiveMonomialCartan using (append; single)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺Hom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import TowerProbeTests using (prefix; evaluate)
open import AdamsTerms using (H)
import ProjectiveOverlap

ab : B →∙ K 4
ab .fst z = mul 2 2 (fst I.s (fst z)) (fst I.s (snd z))
ab .snd = cong (λ z → mul 2 2 z (fst I.s (pt I.Z))) (snd I.s) ∙ mul-zero-left 2 2 _

private
  e = fst (coHom≅coHomRed 1 ℤ/2 (K 1))
  c : coHom 2 ℤ/2 RP.X
  c = ∣ (λ t → fst I.s (line t)) ∣₂
  eq : (b : Bool) → fst (Basis.coordinate 2) c ≡ b → c ≡ RP.bit 2 b
  eq b q = sym (retEq (Basis.coordinate 2) _) ∙ cong (invEq (Basis.coordinate 2))
    (q ∙ sym (Basis.reads 2 b)) ∙ retEq (Basis.coordinate 2) _
  abstract
    reads : c ≡ RP.gen 2
    reads = use (fst (Basis.coordinate 2) c) refl
      where
      use : (b : Bool) → fst (Basis.coordinate 2) c ≡ b → c ≡ RP.gen 2
      use true q = eq true q
      use false q = Empty.rec (β.nonzero (sym (Cubical.Foundations.Equiv.secEq e ∣ I.s ∘∙ β.β ∣₂)
        ∙ cong (fst e) (eq false q) ∙ pres1 (snd (coHom≅coHomRed 1 ℤ/2 (K 1)))))
    product : ∣ (λ z → fst ab (lines z)) ∣₂ ≡ Pair.B.realize (append (single false 2) true 2)
    product = cong₂ (Pair.A.cupH⁺ 2 2)
      (cong (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun 2 fst) reads)
      (cong (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun 2 snd) reads)

  coefficient : AbGroupHom (H B 12) Scalars
  coefficient = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (coHom≅coHomRed 11 ℤ/2 B)))
    (compGroupHom (coHomHom 12 lines) (Pair.coordinate 4 8 12))

  abstract
    base₁ : fst coefficient (SqRed⁺ 10 2 (SqRed⁺ 6 4 (SqRed⁺ 4 2 ∣ ab ∣₂))) ≡ true
    base₁ = cong (λ z → fst (Pair.coordinate 4 8 12)
      (Pair.A.SqH⁺ 10 2 (Pair.A.SqH⁺ 6 4 (Pair.A.SqH⁺ 4 2 z)))) product
      ∙ Pair.product 4 8 (2 ∷ 4 ∷ 2 ∷ []) 2 2
    base₂ : fst coefficient (SqRed⁺ 10 2 (SqRed⁺ 4 6 ∣ ab ∣₂)) ≡ false
    base₂ = cong (λ z → fst (Pair.coordinate 4 8 12)
      (Pair.A.SqH⁺ 10 2 (Pair.A.SqH⁺ 4 6 z))) product
      ∙ Pair.product 4 8 (6 ∷ 2 ∷ []) 2 2

V = L.U 48
input = fst (L.up 48 4) ∣ ab ∣₂
top = prefix 48 12 coefficient
test = compGroupHom (SqRed⁺Hom {A = V} 58 2) top

abstract
  live : fst test (SqRed⁺ 54 4 (SqRed⁺ 52 2 input)) ≡ true
  live = evaluate 48 4 ∣ ab ∣₂ (2 ∷ 4 ∷ 2 ∷ []) coefficient
    (SqRed⁺ 58 2 (SqRed⁺ 54 4 (SqRed⁺ 52 2 input)))
    (L.A.R.word-agrees 48 52 (2 ∷ 4 ∷ 2 ∷ []) input) ∙ base₁
  ignored : fst test (SqRed⁺ 52 6 input) ≡ false
  ignored = evaluate 48 4 ∣ ab ∣₂ (2 ∷ 6 ∷ []) coefficient
    (SqRed⁺ 58 2 (SqRed⁺ 52 6 input))
    (L.A.R.word-agrees 48 52 (2 ∷ 6 ∷ []) input) ∙ base₂

  gap53 : (x : fst (H V 53)) → x ≡ 0ₕ∙ 53
  gap53 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 48 2 (K 53) (isConnectedEM 53) (hLevelEM ℤ/2 53) f)

  gap57 : (x : fst (H V 57)) → x ≡ 0ₕ∙ 57
  gap57 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 48 4 (K 57) (isConnectedEM 57) (hLevelEM ℤ/2 57) f)

  gap59 : (x : fst (H V 59)) → x ≡ 0ₕ∙ 59
  gap59 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 48 5 (K 59) (isConnectedEM 59) (hLevelEM ℤ/2 59) f)

private abstract
  sq-2-2-56 : (x : E 56) → Sq⁺ 58 2 (Sq⁺ 56 2 x) ≡ Sq⁺ 57 3 (Sq⁺ 56 1 x)
  sq-2-2-56 = adem 56 2 2 tt

  square : (x : fst (H V 56)) → SqRed⁺ 58 2 (SqRed⁺ 56 2 x) ≡ SqRed⁺ 57 3 (SqRed⁺ 56 1 x)
  square = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) (funExt λ y → sq-2-2-56 (fst f y)))
abstract
  kills : (x : fst (H V 56)) → fst test (SqRed⁺ 56 2 x) ≡ false
  kills x = cong (fst top) (square x ∙ cong (SqRed⁺ 57 3) (gap57 (SqRed⁺ 56 1 x))
    ∙ pres1 (snd (SqRed⁺Hom {A = V} 57 3))) ∙ pres1 (snd top)
