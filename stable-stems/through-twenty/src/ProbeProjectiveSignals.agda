{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeProjectiveSignals where

-- The character detects both degree-53 directions coming from
-- the integral parameter. The operations used are Sq⁶ and Sq⁴ Sq².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import TowerProbeComparison using (module I; c)
open import ProbeWideMark using (character; agrees; π)
open import ProbeComparisonEntries using (ν)
open import ProbeR43Letters using (u; v)
open import ProbeRotationAxes using (axis₃; live₃; low₃)
open import ProbeProjectiveRestriction using (restrict; kernel)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
import ProbeInputAlong
import ProbeFirstMonomial
import ProbeJointWords
import ProbeCharacterInputs as Inputs
import TowerProbeLines as L
import TowerProbeSecond as S
import ProbeDecoder
import BinarySectionPair
import R43IntegralSpan
import R43PrimaryWords
import PointwiseReduction

parameter = c ∘∙ π
pull = coHomHom∙ {G = ℤ/2} 53 parameter
right = SqRed⁺ 51 2 ∣ ν ∘∙ π ∣₂
private
  module D = Inputs.Given ProbeFirstMonomial.pair using (i; whole; integral)
  module T₀ = ProbeJointWords.On L.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
    using (v62; v422)
  r = compGroupHom (SqRed⁺Hom 53 6) character
  s = compGroupHom (SqRed⁺Hom 53 2) (compGroupHom (SqRed⁺Hom 55 4) character)
  abstract
    e₁ : fst pull u ≡ axis₃
    e₁ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) (funExt λ w →
      R43PrimaryWords.sixth (fst I.s (fst parameter w))
        (λ i → fst (PointwiseReduction.At.reduction 46 i) (fst parameter w))
      ∙ cong (Sq⁺ 51 2) (sym (fst (snd (ProbeInputAlong.low (fst π w) (snd w)))))))
    e₂ : fst pull v ≡ right
    e₂ = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53)
      (funExt λ w → sym (snd (snd (ProbeInputAlong.low (fst π w) (snd w))))))

    ru : fst r (fst pull u) ≡ true
    ru = cong (fst r) e₁ ∙ live₃
    rv : fst r (fst pull v) ≡ false
    rv = cong (fst r) e₂ ∙ cong (fst character)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
      ∙ agrees (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ ν ∣₂)) ∙ T₀.v62
    su : fst s (fst pull u) ≡ false
    su = cong (fst s) e₁ ∙ cong (fst character)
      (cong (SqRed⁺ 55 4) low₃ ∙ pres1 (snd (SqRed⁺Hom 55 4))) ∙ pres1 (snd character)
    sv : fst s (fst pull v) ≡ true
    sv = cong (fst s) e₂ ∙ cong (fst character)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
      ∙ agrees (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 ∣ ν ∣₂))) ∙ T₀.v422
  module Decoder = ProbeDecoder.At (H I.Z 53) (At.red-two I.Z 53) using (scale)
  module P = BinarySectionPair.Along (At.red-two I.Z 53) idGroupHom pull u v r s ru rv su sv
    using (fixes₁; fixes₂; source)
  module All = R43IntegralSpan.Degree53 P.source P.fixes₁ P.fixes₂ using (all)
  module G = AbGroupStr (snd (H I.Z 53))

abstract
  separate : (z : fst (H I.Z 53)) → coHomFun∙ 53 restrict (fst pull z) ≡ 0ₕ∙ 53 → z ≡ 0ₕ∙ 53
  separate z e = sym (All.all z) ∙ cong₂ G._+_ (cong (Decoder.scale u) first)
    (cong (Decoder.scale v) second) ∙ G.+IdL _
    where
    first : fst r (fst pull z) ≡ false
    first = kernel _ (SqRed⁺-natural 53 6 restrict (fst pull z)
      ∙ cong (SqRed⁺ 53 6) e ∙ pres1 (snd (SqRed⁺Hom 53 6)))
    second : fst s (fst pull z) ≡ false
    second = kernel _ (SqRed⁺-natural 55 4 restrict (SqRed⁺ 53 2 (fst pull z))
      ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 restrict (fst pull z)
        ∙ cong (SqRed⁺ 53 2) e ∙ pres1 (snd (SqRed⁺Hom 53 2))) ∙ pres1 (snd (SqRed⁺Hom 55 4)))
