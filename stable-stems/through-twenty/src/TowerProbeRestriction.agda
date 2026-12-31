{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProbeRestriction where

-- Compute the restriction of the test classes to the two projective factors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHom≅coHomRed)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import TowerProbeBase using (module I; B; u)
open import SuspendedProjectiveClass using (K)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Basis
import TowerProjectiveRead as Pair
open IsGroupHom using (pres1)

import HopfInvariantOne.Geometry.ProjectiveMonomialCartan
import BinaryBockstein

private module β = BinaryBockstein.At 0 using (nonzero; β)
line = fst β.β
lines : Pair.X → typ B
lines (a , b) = line a , line b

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

abstract
  class : ∣ (λ z → fst u (lines z)) ∣₂ ≡ Pair.B.realize
    (HopfInvariantOne.Geometry.ProjectiveMonomialCartan.append
      (HopfInvariantOne.Geometry.ProjectiveMonomialCartan.single false 6) true 2)
  class = cong₂ (Pair.A.cupH⁺ 6 2) (cong (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun 6 fst) left)
    (cong (Cubical.Cohomology.EilenbergMacLane.Base.coHomFun 2 snd) reads)
    where
    left : ∣ (λ t → fst TowerProbeBase.cube (line t)) ∣₂ ≡ RP.gen 6
    left = cong₂ (RP.C.cupH⁺ 2 4) reads
      (cong₂ (RP.C.cupH⁺ 2 2) reads reads ∙ RP.cup 2 2 true true) ∙ RP.cup 2 4 true true

open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left)
open import TowerProbeBase using (cube)

sixth : B →∙ K 12
sixth .fst z = mul 6 6 (fst cube (fst z)) (fst cube (fst z))
sixth .snd = cong (λ z → mul 6 6 z (fst cube (pt I.Z))) (snd cube) ∙ mul-zero-left 6 6 _

abstract
  power : ∣ (λ t → fst sixth (lines (t , t))) ∣₂ ≡ RP.gen 12
  power = cong₂ (RP.C.cupH⁺ 6 6) left left ∙ RP.cup 6 6 true true
    where
    left : ∣ (λ t → fst cube (line t)) ∣₂ ≡ RP.gen 6
    left = cong₂ (RP.C.cupH⁺ 2 4) reads
      (cong₂ (RP.C.cupH⁺ 2 2) reads reads ∙ RP.cup 2 2 true true) ∙ RP.cup 2 4 true true
