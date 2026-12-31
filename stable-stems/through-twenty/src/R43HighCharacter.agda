{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43HighCharacter where

-- The character on the integral letter, obtained by composing with
-- the Bockstein and Sq¹, is exactly the two-line test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import PointwiseAdem using (E; add)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙; SqRed⁺Hom)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import PointwiseAdemNormalForm using (adem)
open import Cubical.Data.Unit using (tt)
open import R43HighSpan using (module I; s)
open import BinarySubspace using (Subspace; has; equalizer)
open import R43ProjectiveTest using (test)
import R43ProjectiveTest as P
import R43ProjectiveMark as Mark
import TowerProbeSecond as Second

import IntegralFirstSquare
import PointwiseIntegralFirst
module J = IntegralFirstSquare.Degree 49

test₀ = compGroupHom (coHomHom∙ 59 J.β) Second.χv′
test₁ = compGroupHom (SqRed⁺Hom {A = I.Z} 58 1) test₀
along = compGroupHom (coHomHom∙ 58 Mark.point) test

private
  agree : Subspace (H I.Z 58)
  agree = equalizer {V = Scalars} test₁ along
  abstract
    sq-1-6-52 : (x : E 52) → Sq⁺ 58 1 (Sq⁺ 52 6 x) ≡ Sq⁺ 52 7 x
    sq-1-6-52 = adem 52 1 6 tt

    sq-1-4-54 : (x : E 54) → Sq⁺ 58 1 (Sq⁺ 54 4 x) ≡ Sq⁺ 54 5 x
    sq-1-4-54 = adem 54 1 4 tt

    β : ∣ I.s ∘∙ J.β ∣₂ ≡ SqRed⁺ 51 1 Second.u
    β = cong ∣_∣₂ (PointwiseIntegralFirst.Degree.For.comparison 49 refl (Sq⁺∙ 51 1) refl)
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl)

    first : has agree (SqRed⁺ 52 6 s)
    first = cong (fst Second.χv′) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59)
      (funExt λ y → sq-1-6-52 (fst (I.s ∘∙ J.β) y))) ∙ cong (SqRed⁺ 52 7) β)
      ∙ Second.read71 ∙ sym (cong (fst test)
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)
          ∙ cong (SqRed⁺ 52 6) Mark.reads) ∙ P.ignored)

    second : has agree (SqRed⁺ 54 4 (SqRed⁺ 52 2 s))
    second = cong (fst Second.χv′) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59)
      (funExt λ y → sq-1-4-54 (Sq⁺ 52 2 (fst (I.s ∘∙ J.β) y))))
      ∙ cong (λ z → SqRed⁺ 54 5 (SqRed⁺ 52 2 z)) β)
      ∙ Second.read521 ∙ sym (cong (fst test)
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 58) refl)
          ∙ cong (λ z → SqRed⁺ 54 4 (SqRed⁺ 52 2 z)) Mark.reads) ∙ P.live)
abstract
  computed : (x : fst (H I.Z 58)) → fst test₁ x ≡ fst test (coHomFun∙ 58 Mark.point x)
  computed = R43HighSpan.Degree58.all agree first second
