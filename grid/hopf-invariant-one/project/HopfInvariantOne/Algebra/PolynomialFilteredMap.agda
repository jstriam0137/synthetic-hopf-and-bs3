{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialFilteredMap where

-- A genuine additive map between polynomial rings with different
-- variable types restricts to selected subgroups once its actual
-- selected monomial images satisfy the target kernel condition.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Ring.Properties
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialSelection as Selection

module Construction (I J : Type₀)
  (keep : FCM.FreeComMonoid I → Bool) (other : FCM.FreeComMonoid J → Bool)
  (f : AbGroupHom (CommRing→AbGroup (CP.PolynomialRing I))
                 (CommRing→AbGroup (CP.PolynomialRing J))) where
  module Source = Selection.Construction I
  module Target = Selection.Construction J
  module From = Source.Subset keep
  module To = Target.Subset other
  module P = Source.Presentation
  private
    R = CP.PolynomialRing I
    S = CP.PolynomialRing J
    GroupS = CommRing→AbGroup S
    module R = CommRingStr (R .snd)
    module S = CommRingStr (S .snd)
    module RT = RingTheory (CommRing→Ring R)

  module Restriction
    (basis-respects : (m : FCM.FreeComMonoid I) → keep m ≡ true
      → To.discard .fst (f .fst (P.monomial-value m)) ≡ S.0r) where

    private
      afterDecode : AbGroupHom Source.S.Total GroupS
      afterDecode = compGroupHom (compGroupHom P.decode-additive f) To.discard

      decode-basis-zero : (m : FCM.FreeComMonoid I) → P.decode (P.base m false) ≡ R.0r
      decode-basis-zero m = RT.0LeftAnnihilates (P.monomial-value m)

      decode-basis-one : (m : FCM.FreeComMonoid I) → P.decode (P.base m true) ≡ P.monomial-value m
      decode-basis-one m = R.·IdL (P.monomial-value m)

      basis-image : (m : FCM.FreeComMonoid I) (b : Bool) → keep m ≡ true
        → afterDecode .fst (P.base m b) ≡ S.0r
      basis-image m false chosen = cong (λ z → To.discard .fst (f .fst z)) (decode-basis-zero m)
        ∙ cong (To.discard .fst) (IsGroupHom.pres1 (f .snd))
        ∙ IsGroupHom.pres1 (To.discard .snd)
      basis-image m true chosen = cong (λ z → To.discard .fst (f .fst z)) (decode-basis-one m)
        ∙ basis-respects m chosen

      on-basis : (m : FCM.FreeComMonoid I) (b : Bool)
        → afterDecode .fst (Source.S.select keep .fst (P.base m b)) ≡ S.0r
      on-basis m b = cases (keep m) refl
        where
        cases : (selected : Bool) → keep m ≡ selected
          → afterDecode .fst (Source.S.select keep .fst (P.base m b)) ≡ S.0r
        cases false excluded = cong (afterDecode .fst) (Source.S.select-excluded keep m b excluded)
          ∙ IsGroupHom.pres1 (afterDecode .snd)
        cases true chosen = cong (afterDecode .fst) (Source.S.select-included keep m b chosen)
          ∙ basis-image m b chosen

    projected-zero : (x : Source.S.Total .fst)
      → afterDecode .fst (Source.S.select keep .fst x) ≡ S.0r
    projected-zero = Source.S.hom-agreement GroupS
      (compGroupHom (Source.S.select keep) afterDecode) trivGroupHom on-basis

    restrict : AbGroupHom From.Group To.Group
    restrict .fst x = f .fst (x .fst) ,
      (cong (λ z → To.discard .fst (f .fst z)) (sym (P.decode-encode (x .fst)))
       ∙ cong (afterDecode .fst) (sym (From.encoded-fixed x))
       ∙ projected-zero (P.encode .fst (x .fst)))
    restrict .snd = makeIsGroupHom λ x y → kerGroup≡ To.discard
      (IsGroupHom.pres· (f .snd) (x .fst) (y .fst))

    underlying : (x : From.Group .fst) → restrict .fst x .fst ≡ f .fst (x .fst)
    underlying x = refl
