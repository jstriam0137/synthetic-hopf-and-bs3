{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeWideMark where

-- The fixed comparison fibre over U⁺, realising both the readout
-- of degree 59 and the compatible null of the input in degree 60.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)

private module ProbeCharacterExtension where
  -- Descend the comparison of two characters from the ambient
  -- classes along a surjective restriction map.

  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import ProbeCharacter using (module B; χ)

  module On {G U V W : Pointed₀} (p : U →∙ G) (d : V →∙ U) (t : W →∙ V)
    (a : χ W) (b : fst (H U 63) → Bool) (base : fst (H G 59) → Bool)
    (left : (z : fst (H G 59)) → fst a (coHomFun∙ 59 t (coHomFun∙ 59 d (coHomFun∙ 59 p z))) ≡ base z)
    (right : (z : fst (H G 59)) → b (SqRed⁺ 59 4 (coHomFun∙ 59 p z)) ≡ base z)
    (onto : isSurjective (coHomHom∙ {G = ℤ/2} 59 p)) where
    abstract
      measures : (x : fst (H U 59)) → fst a (coHomFun∙ 59 t (coHomFun∙ 59 d x)) ≡ b (SqRed⁺ 59 4 x)
      measures x = T.rec (B.is-set _ _) (λ { (z , h) → step z h }) (onto x)
        where
        step : (z : fst (H G 59)) → coHomFun∙ 59 p z ≡ x →
          fst a (coHomFun∙ 59 t (coHomFun∙ 59 d x)) ≡ b (SqRed⁺ 59 4 x)
        step z h = cong (λ z → fst a (coHomFun∙ 59 t (coHomFun∙ 59 d z))) (sym h)
          ∙ left z ∙ sym (right z) ∙ cong (λ v → b (SqRed⁺ 59 4 v)) h

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import PointwiseProbeNull using (input; module P)
open import ChosenProbe using (c; reads; U)
import ChosenProbe as Ch
import ProbeInputAlong
import ProbeChosenIntegral as T
import ProbeWideCharacter
import ProbeMeasurement

import ProbeJointCharacter
import ProbeCharacterInputs as Inputs
import ProbeFirstMonomial
import TowerProbeLines
import TowerProbeSecond

private
  module A = ProbeWideCharacter.On T.chosen T.at-zero
    using (W; agrees; character; f; full; gap44; kills; original; to-G; to-U; π)
  module M = ProbeMeasurement.On c reads using (character; fourth; pull59)
  module D = Inputs.Given ProbeFirstMonomial.pair using (i)
  module J = ProbeJointCharacter.With TowerProbeLines.χp TowerProbeSecond.χv′ D.i using (on-G)
open A public using (W; to-U; to-G; π; f; full; gap44; character; kills; agrees)

abstract
  null : input ∘∙ to-U ≡ const∙ _ _
  null = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60)
    (funExt λ y → ProbeInputAlong.value (fst π y) (snd y))

private
  module R = ProbeCharacterExtension.On Ch.to-G P.d to-U character
    (fst M.character) (fst J.on-G) A.original M.fourth M.pull59 using (measures)

abstract
  measures : (z : fst (H U 59)) → fst character
    (coHomFun∙ 59 to-U (coHomFun∙ 59 P.d z)) ≡ fst M.character (SqRed⁺ 59 4 z)
  measures = R.measures
