{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TurnGenerator where

-- Iterate the turn map to obtain a class with a nonzero norm obstruction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; idfun∙)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.Range using (module Stem)
open import SuspendedEtaChain using (η₃; η₃-nonzero)
open import SuspendedClasses using (normalize)
open import TurnAdjunction using (S; Detected; pull; pointed)
import TurnCalibration as Calibration
open import TwoComponents using (from; paths; Two)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr)
open import StableStems.ClassicalLow using (first)
import EvenSquareNorm

private
  module H = Stem 1 using (on-representative; stabilize; suspend)

  Y = (Ω^ 19) (S₊∙ 21)

  loops : ℕ → Pointed₀ → Pointed₀
  loops zero T = T
  loops (suc n) T = loops n (Ω T)

  F : (n : ℕ) → S (n + 2) →∙ S (n + 1)
  F zero = HopfMap
  F (suc n) = H.suspend η₃ n

  advance : (n : ℕ) → F (suc n) ≡ suspMap (n + 2) (F n)
  advance zero = refl
  advance (suc n) = refl

  abstract
    iterate : (n : ℕ) (T : Pointed₀) →
      Detected (n + 2) (n + 1) (fst (F n)) T →
      Detected 2 1 (fst HopfMap) (loops n T)
    iterate zero T d = d
    iterate (suc n) T d = iterate n (Ω T) (pull (n + 2) (n + 1) (fst (F n)) T
      (subst (λ f → Detected (suc (n + 2)) (suc (n + 1)) (fst f) T)
        (advance n ∙ sym (normalize (n + 2) (F n))) d))

    survives : ∣ F 19 ∣₂ ≡ 1π' 22 → ⊥
    survives p = η₃-nonzero (isoFunInjective (equivToIso (fst (H.stabilize 18))) _ _
      (H.on-representative η₃ 18 ∙ p ∙ sym (IsGroupHom.pres1 (snd (H.stabilize 18)))))

    higher : Detected 21 20 (fst (F 19)) (S₊∙ 21)
    higher = idfun∙ _ , λ h → survives (cong ∣_∣₂ (pointed (F 19) h))

    detector : Detected 2 1 (fst HopfMap) Y
    detector = iterate 19 (S₊∙ 21) higher

  module G = EvenSquareNorm.At (Ω (S₊∙ 21)) using (Z; detect; swap)
  module C = Calibration.At Y using (Z)

  abstract
    generic : Calibration.At.Test Y
    generic = Calibration.Proof.obstruction Y detector

    choice : (x y : C.Z) → Two (x ≡ y)
    choice = paths (Ω (Ω Y)) (isHomogeneousPath _ _)
      (from (invEquiv (compEquiv (fst (first 18))
        (isoToEquiv (fst (π'Gr≅πGr 21 (S₊∙ 21)))))))

abstract
  obstruction : Σ[ z ∈ G.Z ] (EvenSquareNorm.Zero G.swap z refl → ⊥)
  obstruction = G.detect (generic choice)
