{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationAxes where

-- Directions that vary the three coordinates independently without
-- changing their low squares or the degree-60 observation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Data.Bool using (true)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open import ProbeComparisonEntries using (α; ν; ι)
open import PointwiseProbeNull using (module P)
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W; π; to-U; to-G; character; agrees)
import ProbeJointCharacter
import ProbeJointWords
import ProbeCharacterInputs as Inputs
import ProbeFirstMonomial
import TowerProbeLines as L
import TowerProbeSecond as S

open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomHom∙)
open import AdamsTerms using (module At)
import ProbeAdem
import ProbeIntegralEquation
import ProbeRestriction
open import TowerProbeEquations using (module C)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

a = ∣ α ∘∙ π ∣₂
u = ∣ ν ∘∙ π ∣₂
axis₂ = SqRed⁺ 51 1 u
axis₃ = SqRed⁺ 51 2 a
axis₄ = SqRed⁺ 52 2 axis₂

private
  module D = Inputs.Given ProbeFirstMonomial.pair using (i; integral; whole)
  module J = ProbeJointCharacter.With L.χp S.χv′ D.i using (high; test)
  module V = ProbeJointWords.On L.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
    using (v431; x62)
  module F = Exact.Functor ℤ/2 55 using (compose)
  module A = AbGroupStr (snd (H W 55))
  abstract
    reads521 : fst J.test (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 ∣ ν ∣₂))) ≡ true
    reads521 = cong (fst J.test) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
      ∙ J.high (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 (ι 51)))) ∙ S.read521

    low : SqRed⁺ 51 1 a ≡ 0ₕ∙ 52
    low = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)
      ∙ cong (coHomFun∙ 52 to-G) ProbeIntegralEquation.first ∙ pres1 (snd (coHomHom∙ 52 to-G))

    total : SqRed⁺ 52 3 axis₂ A.+ SqRed⁺ 51 4 a ≡ A.0g
    total = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
      ∙ sym (F.compose (P.d ∘∙ to-U) ChosenProbe.to-G C.h)
      ∙ cong (coHomFun∙ 55 (P.d ∘∙ to-U)) (ProbeRestriction.On.low c reads)
      ∙ pres1 (snd (coHomHom∙ 55 (P.d ∘∙ to-U)))

    relation : SqRed⁺ 51 4 a ≡ SqRed⁺ 52 3 axis₂
    relation = sym (A.+IdL _) ∙ cong (A._+ SqRed⁺ 51 4 a) (sym (At.red-two W 55 (SqRed⁺ 52 3 axis₂)))
      ∙ sym (A.+Assoc _ _ _) ∙ cong (SqRed⁺ 52 3 axis₂ A.+_) total ∙ A.+IdR _

  module E = ProbeAdem.Third.Given W a u low relation
  module R = ProbeAdem.Rotation W using (closed; drops; first-two)

open E public using () renaming (two to low₃; first to first₃; second to second₃)
abstract
  low₂ : SqRed⁺ 52 1 axis₂ ≡ 0ₕ∙ 53
  low₂ = R.closed u
  zero₄ : SqRed⁺ 55 5 (SqRed⁺ 54 1 axis₄) ≡ 0ₕ∙ 60
  zero₄ = R.drops u

  live₄ : fst character (SqRed⁺ 54 5 axis₄) ≡ true
  live₄ = cong (fst character) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
    ∙ agrees (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 ∣ ν ∣₂))) ∙ reads521

  live₂ : fst character (SqRed⁺ 54 5 (SqRed⁺ 52 2 axis₂)) ≡ true
  live₂ = live₄

  live₃ : fst character (SqRed⁺ 53 6 axis₃) ≡ true
  live₃ = cong (fst character) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
    ∙ agrees (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ α ∣₂)) ∙ V.x62

  live₄₁ : fst character (SqRed⁺ 55 4 (SqRed⁺ 54 1 axis₄)) ≡ true
  live₄₁ = cong (fst character) (cong (SqRed⁺ 55 4) (R.first-two u)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
    ∙ agrees (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 ∣ ν ∣₂))) ∙ V.v431
