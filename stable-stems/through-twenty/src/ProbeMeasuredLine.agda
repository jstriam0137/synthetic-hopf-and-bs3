{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMeasuredLine where

-- Read the degree-63 character in the same line as the three-cell invariant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import TowerProbeEquations using (module I; module C)
open import TowerProbe using (G)
open import ThreeCellNormalized using (D)
open import ThreeCellLines using (third)
open import ProbePlusMeasurements using (module On)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import ProbeDecoder
import ProbeSixthRow
import ProbeRestriction

module L = ProbeDecoder.At (H D 63) (At.red-two D 63)
module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open On c e using (U⁺; character; project; marked; bockstein)
  χ : AbGroupHom (H U⁺ 63) (H D 63)
  χ = compGroupHom character (L.line third)
  abstract
    reads : fst χ (coHomFun∙ 63 project C.a) ≡ third
    reads = cong (L.scale third) marked
    first : (z : fst (H U⁺ 62)) → fst χ (SqRed⁺ 62 1 z) ≡ 0ₕ∙ 63
    first z = cong (L.scale third) (bockstein z)
    top : SqRed⁺ 61 2 (SqRed⁺ 60 1 (coHomFun∙ 60 project C.augmented)) ≡
      coHomFun∙ 63 project C.a
    top = sym (SqRed⁺-natural 61 2 project (SqRed⁺ 60 1 C.augmented)
      ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 project C.augmented))
      ∙ cong (λ z → coHomFun∙ 63 project (SqRed⁺ 61 2 z)) ProbeSixthRow.first

    second : SqRed⁺ 60 2 (coHomFun∙ 60 project C.augmented) ≡ 0ₕ∙ 62
    second = sym (SqRed⁺-natural 60 2 project C.augmented) ∙ cong (coHomFun∙ 62 project) ProbeSixthRow.second
      ∙ SqRed⁺-natural 55 7 project C.h ∙ cong (SqRed⁺ 55 7) low ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 55 7))
      where
      low : coHomFun∙ 55 project C.h ≡ 0ₕ∙ 55
      low = sym (Functor.compose ℤ/2 55 (On.d c e) (On.to-G c e) C.h)
        ∙ cong (coHomFun∙ 55 (On.d c e)) (ProbeRestriction.On.low c e)
        ∙ pres1 (snd (coHomHom∙ 55 (On.d c e)))
