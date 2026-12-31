{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFibreProjection where

-- Read the five defining equations on the joint fibre. For the
-- integral rows we take the mod-two reduction of the fibre path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbe using (G; v)
open import TowerProbeEquations using (module C; module I; module From; m; eighth)
import TowerProbeFibres as F
import ProbeRows
open import AdamsTerms using (H)

abstract
  reads : ∣ m ∣₂ ≡ C.m
  reads = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)

  reads-eighth : ∣ eighth ∣₂ ≡ C.eighth
  reads-eighth = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open From c public using (U; p₀; to-G)

  pull : (d : ℕ) → fst (H G d) → fst (H U d)
  pull d = coHomFun∙ d to-G

  b : G →∙ F.I.Z
  b = F.r ∘∙ v

  abstract
    low : pull 55 C.h ≡ 0ₕ∙ 55
    low = cong (pull 55) (sym e) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
        (funExt λ y → cong (fst I.s) (cong fst (snd y)) ∙ snd I.s))

    high : pull 64 C.eighth ≡ 0ₕ∙ 64
    high = cong (pull 64) (sym reads-eighth) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64)
        (funExt λ y i → fst (snd (snd y i))))

    fourth : pull 64 (SqRed⁺ 60 4 C.m) ≡ 0ₕ∙ 64
    fourth = cong (λ z → pull 64 (SqRed⁺ 60 4 z)) (sym reads) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64)
        (funExt λ y i → snd (snd (snd y i))))

    tenth : pull 62 ProbeRows.q ≡ 0ₕ∙ 62
    tenth = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62)
      (funExt λ y i → fst (snd (fst (snd (fst y))) i)))

    ninth : pull 63 ∣ F.I.s ∘∙ b ∣₂ ≡ 0ₕ∙ 63
    ninth = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
      (funExt λ y → cong (fst F.I.s) (cong snd (snd (fst (snd (fst y))))) ∙ snd F.I.s))
