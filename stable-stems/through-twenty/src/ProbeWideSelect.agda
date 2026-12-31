{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeWideSelect where

-- Comparison on U⁺ for every extension of the degree-63 character.
-- The degree-59 class Sq⁸x fixes the value one.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsTerms using (H)

private module ProbeCharacterLift where
  -- Lift the character comparison from U to a fibre over U.

  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import ProbeCharacter using (module B; χ)

  module On {U V W : Pointed₀} (d : V →∙ U) (t : W →∙ V)
    (a : χ W) (b : fst (H U 63) → Bool)
    (read : (z : fst (H U 59)) → fst a (coHomFun∙ 59 t (coHomFun∙ 59 d z)) ≡ b (SqRed⁺ 59 4 z))
    (onto : isSurjective (coHomHom∙ {G = ℤ/2} 59 d))
    (m : fst (H V 63) → Bool)
    (am : (x : fst (H U 63)) → m (coHomFun∙ 63 d x) ≡ b x) where
    abstract
      reads⁺ : (x : fst (H V 59)) → fst a (coHomFun∙ 59 t x) ≡ m (SqRed⁺ 59 4 x)
      reads⁺ x = T.rec (B.is-set _ _) (λ { (v , t) → step v t }) (onto x)
        where
        step : (v : fst (H U 59)) → coHomFun∙ 59 d v ≡ x →
          fst a (coHomFun∙ 59 t x) ≡ m (SqRed⁺ 59 4 x)
        step v t′ = cong (λ z → fst a (coHomFun∙ 59 t z)) (sym t′)
          ∙ read v ∙ sym (am (SqRed⁺ 59 4 v))
          ∙ cong m (SqRed⁺-natural 59 4 d v ∙ cong (SqRed⁺ 59 4) t′)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Data.Bool using (Bool; true)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import SuspendedProjectiveClass using (K)
open import TowerProbe using (x)
open import TowerProbeComparison using (g)
open import ProbeComparisonEntries using (α)
open import PointwiseProbeNull using (module P)
open import ChosenProbe using (c; reads; U; to-G)
open import ProbeWideMark using (to-U; character; measures)
open import ProbeCharacter using (module B)

import ProbeChosenIntegral
import ProbeWideCharacter
import ProbePlusComparison
import ProbeMeasurement
import ProbeJointCharacter
import ProbeJointWords
import ProbeCharacterInputs as Inputs
import ProbeFirstMonomial
import TowerProbeLines as L
import TowerProbeSecond as S

open P using (U⁺; d)
private
  module A = ProbeWideCharacter.On ProbeChosenIntegral.chosen ProbeChosenIntegral.at-zero
    using (original)
  module M = ProbeMeasurement.On c reads using (character)
  module N = ProbePlusComparison.On.At (c , reads) 59 1 refl (22 , refl) using (onto)
  module D = Inputs.Given ProbeFirstMonomial.pair using (i; integral; whole)
  module J = ProbeJointCharacter.With L.χp S.χv′ D.i using (base; on-G; test)
  module V = ProbeJointWords.On L.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
    using (x8)

source : U⁺ →∙ K 59
source = ((Sq⁺∙ 51 8 ∘∙ x) ∘∙ to-G) ∘∙ d

private
  abstract
    right : coHomFun∙ {G = ℤ/2} 59 g (SqRed⁺ 51 8 ∣ x ∣₂) ≡ SqRed⁺ 51 8 ∣ α ∣₂
    right = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

    reads8 : fst J.on-G (SqRed⁺ 51 8 ∣ x ∣₂) ≡ true
    reads8 = sym (J.base (SqRed⁺ 51 8 ∣ x ∣₂)) ∙ cong (fst J.test) right ∙ V.x8

abstract
  live : fst character (coHomFun∙ 59 to-U ∣ source ∣₂) ≡ true
  live = A.original (SqRed⁺ 51 8 ∣ x ∣₂) ∙ reads8

module For (m : fst (H U⁺ 63) → Bool)
  (am : (x : fst (H U 63)) → m (coHomFun∙ 63 d x) ≡ fst M.character x) where
  open ProbeCharacterLift.On d to-U character (fst M.character) measures N.onto m am public using (reads⁺)
