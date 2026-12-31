{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeJointWords where

-- Explicit readings of the projective, universal, and integral columns.
-- The high equation Sq⁴h cancels between the first two axes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Bool using (false; true)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import SuspendedProjectiveClass using (K)
open import ProbeCharacter using (χ; module B)
open import ProbeCharacterConditions using (Projective; Second; Integral; Drops)
open import TowerProbe using (P)
open import TowerProbeComparison using (X; module I; g; c)
open import ProbeComparisonEntries using (α; ν; main; iG; ic; ι) renaming (χ to letter)
open import ProbeSecondaryClass using (Z)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

import ProbeJointCharacter
import TowerProbeEquations

module On (p : χ P) (h : χ (K 51)) (i : χ I.Z) (whole : χ Z)
  (pa : Projective p) (ha : Second h) (ia : Integral i whole) where
  private
    module J = ProbeJointCharacter.With p h i using (high; low; middle; test)
    module L = Projective {p} pa using (read44; read62; read8)
    module M = Second {h} ha using (read422; read431; read62; read8)
    module N = Integral {i} {whole} ia using (drops; four; six; twelve)
    module D = Drops {I.Z} {i} N.drops
    module F = Exact.Functor ℤ/2 59
  open J public using (test)

  abstract
    x8 : fst test (SqRed⁺ 51 8 ∣ α ∣₂) ≡ true
    x8 = cong (fst test) same ∙ J.middle (SqRed⁺ 51 8 (ι 51)) ∙ cong (fst p) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)) ∙ L.read8
      where
      same : (SqRed⁺ 51 8 ∣ α ∣₂) ≡ coHomFun∙ {G = ℤ/2} 59 α (SqRed⁺ 51 8 (ι 51))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    x62 : fst test (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ α ∣₂)) ≡ true
    x62 = cong (fst test) same ∙ J.middle (SqRed⁺ 53 6 (SqRed⁺ 51 2 (ι 51))) ∙ cong (fst p) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)) ∙ L.read62
      where
      same : (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ α ∣₂)) ≡ coHomFun∙ {G = ℤ/2} 59 α (SqRed⁺ 53 6 (SqRed⁺ 51 2 (ι 51)))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    x44 : fst test (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ α ∣₂)) ≡ true
    x44 = cong (fst test) same ∙ J.middle (SqRed⁺ 55 4 (SqRed⁺ 51 4 (ι 51))) ∙ cong (fst p) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)) ∙ L.read44
      where
      same : (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ α ∣₂)) ≡ coHomFun∙ {G = ℤ/2} 59 α (SqRed⁺ 55 4 (SqRed⁺ 51 4 (ι 51)))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    v8 : fst test (SqRed⁺ 51 8 ∣ ν ∣₂) ≡ true
    v8 = cong (fst test) same ∙ J.high (SqRed⁺ 51 8 (ι 51)) ∙ M.read8
      where
      same : (SqRed⁺ 51 8 ∣ ν ∣₂) ≡ coHomFun∙ {G = ℤ/2} 59 ν (SqRed⁺ 51 8 (ι 51))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    v62 : fst test (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ ν ∣₂)) ≡ false
    v62 = cong (fst test) same ∙ J.high (SqRed⁺ 53 6 (SqRed⁺ 51 2 (ι 51))) ∙ M.read62
      where
      same : (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ ν ∣₂)) ≡ coHomFun∙ {G = ℤ/2} 59 ν (SqRed⁺ 53 6 (SqRed⁺ 51 2 (ι 51)))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    v422 : fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 ∣ ν ∣₂))) ≡ true
    v422 = cong (fst test) same ∙ J.high (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 (ι 51)))) ∙ M.read422
      where
      same : (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 ∣ ν ∣₂))) ≡ coHomFun∙ {G = ℤ/2} 59 ν (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 (ι 51))))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    v431 : fst test (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂))) ≡ true
    v431 = cong (fst test) same ∙ J.high (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 (ι 51)))) ∙ M.read431
      where
      same : (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂))) ≡ coHomFun∙ {G = ℤ/2} 59 ν (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 (ι 51))))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    c642 : fst test (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ letter ∣₂))) ≡ false
    c642 = cong (fst test) same ∙ J.low (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂))) ∙ N.six
      where
      same : (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ letter ∣₂))) ≡ coHomFun∙ {G = ℤ/2} 59 c (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    c4242 : fst test (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ letter ∣₂)))) ≡ true
    c4242 = cong (fst test) same ∙ J.low (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)))) ∙ N.four
      where
      same : (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ letter ∣₂)))) ≡ coHomFun∙ {G = ℤ/2} 59 c (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂))))
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    c12 : fst test (SqRed⁺ 47 12 ∣ letter ∣₂) ≡ false
    c12 = cong (fst test) same ∙ J.low (SqRed⁺ 47 12 ∣ I.s ∣₂) ∙ N.twelve
      where
      same : (SqRed⁺ 47 12 ∣ letter ∣₂) ≡ coHomFun∙ {G = ℤ/2} 59 c (SqRed⁺ 47 12 ∣ I.s ∣₂)
      same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    h-zero : fst test (coHomFun∙ 59 g (SqRed⁺ 55 4 TowerProbeEquations.C.h)) ≡ false
    h-zero = cong (fst test) (SqRed⁺-natural 55 4 g TowerProbeEquations.C.h
      ∙ cong (SqRed⁺ 55 4) expand ∙ pres· (snd (SqRed⁺Hom {A = X} 55 4))
        (SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂)) (SqRed⁺ 51 4 ∣ α ∣₂))
      ∙ pres· (snd test) (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂))) (SqRed⁺ 55 4 (SqRed⁺ 51 4 ∣ α ∣₂))
      ∙ cong₂ B._+_ v431 x44
      where
      expand : coHomFun∙ {G = ℤ/2} 55 g TowerProbeEquations.C.h
        ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂) +ₕ∙ SqRed⁺ 51 4 ∣ α ∣₂
      expand = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
