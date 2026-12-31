{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbePlusMeasurements where

-- Scalar readings of the low ambiguities agree before and after the
-- degree-64 integral relation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H)
open IsGroupHom

open import TowerProbe using (G; ip; iv)
open import TowerProbeEquations using (module I; module C)
open import SteenrodCoefficient using (module B)
import ProbePlusCohomology
import ProbeMeasurement
import ProbeBlend as Mix
import TowerProbeLines as A
import TowerProbeSecond as V
import SqThreeFromTwo

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlusCohomology.On c e public
  module Old = ProbeMeasurement.On c e using (reads; fourth)

  abstract
    reads⁺ : (z : fst (H G 63)) → fst character (coHomFun∙ 63 project z) ≡ fst Mix.χ₀ z
    reads⁺ z = reads-G z ∙ Old.reads z

    fourth : (z : fst (H G 59)) → fst character (SqRed⁺ 59 4 (coHomFun∙ 59 project z)) ≡
      fst A.χp (coHomFun∙ 59 ip z) B.+ fst V.χv′ (coHomFun∙ 59 iv z)
    fourth z = cong (fst character) (sym (SqRed⁺-natural 59 4 project z))
      ∙ reads-G (SqRed⁺ 59 4 z)
      ∙ cong (fst M.character) (SqRed⁺-natural 59 4 to-G z) ∙ Old.fourth z

    third : (z : fst (H U⁺ 60)) → SqRed⁺ 60 2 z ≡ 0ₕ∙ 62 → fst character (SqRed⁺ 60 3 z) ≡ false
    third z q = cong (fst character) (SqThreeFromTwo.third {X = U⁺} 60 z q) ∙ pres1 (snd character)
