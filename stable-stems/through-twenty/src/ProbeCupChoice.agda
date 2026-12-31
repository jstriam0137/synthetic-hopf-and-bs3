{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCupChoice where

open import Cubical.Data.Unit using (tt)

-- A fixed integral equation for the comparison fibre. The witness
-- is a map, and only its cohomological specification uses truncation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module ProbeCupLift where
  -- Construct the integral class over CP∞ × CP∞, before suspension.
  -- No choice of a lift from a mere existence theorem is involved.
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; coHomFun∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import TowerProbeBase using (module I; B; u)
  import IntegralCartan
  open ST using (∣_∣₂)

  module C = IntegralCartan.On B
  open C using (Red; H; SqH⁺; cupH⁺; Squares)
  private
    x y : B →∙ I.Z
    x = fst , refl
    y = snd , refl

    abstract
      first : (p : B →∙ I.Z) → SqH⁺ 2 1 (Red 0 p) ≡ 0ₕ 3
      first p = cong (ST.map fst) (cong (coHomFun∙ 3 p) (I.gap (Sq⁺∙ 2 1 ∘∙ I.s)))

    module X = C.By x (first x) using (step)
    module Y = C.By y (first y) using (single)
    a = Red 0 x
    b = Red 0 y

    ab = cupH⁺ 2 2 a b
    aab = cupH⁺ 2 4 a ab
    input = cupH⁺ 2 6 a aab

    abstract
      reorder : input ≡ ∣ fst u ∣₂
      reorder = cong (cupH⁺ 2 6 a) (C.combine 2 a a 2 b)
        ∙ C.combine 4 a (cupH⁺ 2 2 a a) 2 b

  abstract
    result : C.Represents 10 (SqH⁺ 8 4 ∣ fst u ∣₂)
    result = C.change (cong (SqH⁺ 8 4) reorder)
      (X.step 4 aab (X.step 2 ab (X.step 0 b Y.single)) 4)

open import Cubical.Data.List.Base using ([]; _∷_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import TowerProbeBase using (B; P; module L; a; b; u; value)
open import TowerProbeEquations using (module C; module I)

import SuspendedReduction
import SphereReductionDomain
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
open import SuspendedProjectiveClass using (suspend-null)
open import PointwiseEven using (Odd)
open ST using (∣_∣₂)

private
  module J = SphereReductionDomain.At 11 using (Z; s)
  z : B →∙ J.Z
  z = fst ProbeCupLift.result

  abstract
    bottom : ∣ J.s ∘∙ z ∣₂ ≡ SqRed⁺ 8 4 ∣ u ∣₂
    bottom = T.rec (ST.squash₂ _ _)
      (λ h → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 12) h))
      (Iso.fun ST.PathIdTrunc₀Iso (fst (snd ProbeCupLift.result)))

  module R = SuspendedReduction.From B 12 (10 , refl) z

  abstract
    even : (k i : ℕ) → Odd i →
      Sq⁺∙ (k + 12) i ∘∙ (SuspendedReduction.reduce (k + 12) ∘∙ R.raise k)
      ≡ const∙ _ _
    even zero i h = cong (λ q → Sq⁺∙ 12 i ∘∙ (J.s ∘∙ q)) R.bottom
      ∙ →∙Homogeneous≡ (isHomogeneousEM _) (funExt λ x → snd (snd ProbeCupLift.result) x i h)
    even (suc k) i h = cong (Sq⁺∙ (suc (k + 12)) i ∘∙_) (R.successor k)
      ∙ Sq⁺-cup-suspend (k + 12) i (SuspendedReduction.reduce (k + 12) ∘∙ R.raise k)
      ∙ suspend-null ((k + 12) + i) (even k i h)

chosen : P →∙ I.Z
chosen = R.raise 43

abstract
  agrees : ∣ I.s ∘∙ chosen ∣₂ ≡ ∣ b ∣₂
  agrees = R.agrees 43 ∙ L.agrees 43 12 ∣ J.s ∘∙ z ∣₂ ∙ cong (fst (L.up 43 12)) bottom
    ∙ L.A.R.faithful 43 55 _ _ (L.reads-word 43 8 ∣ u ∣₂ (4 ∷ [])
      ∙ sym (L.A.R.word-agrees 43 51 (4 ∷ []) (fst (L.up 43 8) ∣ u ∣₂)))
    ∙ cong (SqRed⁺ 51 4) (sym value)

  third : Sq⁺∙ 55 3 ∘∙ (I.s ∘∙ chosen) ≡ const∙ _ _
  third = even 43 3 tt
