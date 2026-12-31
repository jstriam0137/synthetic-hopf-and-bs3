{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenEtaInclusion where

-- Multiplication by η includes the two marked classes as the
-- first and third axes in stem seventeen. Consequently every
-- class in stem fourteen is killed by η², since η³ is even.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
import OrderTwoThirdImage
open import StableStems.ClassicalLow using (first)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import EtaStarStable using (Y; by-eta)
open import HopfWitnesses using (η₆₀; η₆₁; η₆₂)
import SixteenMarked as A
import SeventeenMarked as B
import SeventeenExponent
open IsGroupHom

open import AlternatingAxes using (module Given)
open Given A.chart B.chart by-eta (cong (fst by-eta) A.first ∙ sym B.first)
  (cong (fst by-eta) A.second ∙ sym B.third) public

private module L = GroupStr (snd Y)

private
  H = Stem.G 3 55
  c : fst H
  c = ∣ (η₆₀ ∘∙ η₆₁) ∘∙ η₆₂ ∣₂
  abstract
    order : pos 2 ℤ[ H ]· c ≡ 1π' 63
    order = sym (homPresℤ· g ∣ η₆₂ ∣₂ (pos 2))
      ∙ cong (fst g) (Chart.period 1 (Stem.G 1 59) (first 59) ∣ η₆₂ ∣₂)
      ∙ pres1 (snd g)
      where
      g : GroupHom (Stem.G 1 59) H
      g = π'∘∙Hom 62 (η₆₀ ∘∙ η₆₁)

    cube : (u : S₊∙ 60 →∙ S₊∙ 46) → ∣ ((u ∘∙ η₆₀) ∘∙ η₆₁) ∘∙ η₆₂ ∣₂ ≡ L.1g
    cube u = cong ∣_∣₂ (cong (_∘∙ η₆₂) (∘∙-assoc u η₆₀ η₆₁)
      ∙ ∘∙-assoc u (η₆₀ ∘∙ η₆₁) η₆₂)
      ∙ OrderTwoThirdImage.Given.vanishes {H} {Y} (third-stem 55) SeventeenExponent.twice
        (π'∘∙Hom 62 u) c order

abstract
  vanishes : (u : S₊∙ 60 →∙ S₊∙ 46) → ∣ (u ∘∙ η₆₀) ∘∙ η₆₁ ∣₂ ≡ 1π' 62
  vanishes u = injective ∣ (u ∘∙ η₆₀) ∘∙ η₆₁ ∣₂ (cube u)
