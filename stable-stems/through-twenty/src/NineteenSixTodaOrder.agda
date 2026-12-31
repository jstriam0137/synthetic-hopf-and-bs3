{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixTodaOrder where

-- For every member x of the bracket, 16x is exactly 8W₆σ².
-- This pins down the order before choosing either nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import KernelLabels using (widen)
open import LowProducts using (ν; η)
open import SixMooreValue using (module Triple)
open import NineteenSixMidpoint using (two; module Given)
open import NineteenSixToda using (v; h; suspended; module Bracket)
import NineteenSixKernel as K
import TodaRightReading
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import SixthTrace using (module W)
open import NineteenSixOrder using (Long)
open import NineteenMuVariation public using (axis)
open S using (∣_∣₂)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NineteenSixExact using (A₆; c₆; sixteen)
open import NineteenSixBound using (attach)
open import NineteenSixSaturation using (d)

private
  module A = TodaRightReading.At (ν 1) (η 6) v 2
  module C = A.A.A
  test = Torsion.scale A₆ c₆ 8
  abstract
    left : (z : fst C.L) → isInKer test (pos 2 ℤ[ A₆ ]· fst C.pre z)
    left = S.elim (λ _ → S.isSetPathImplicit) λ g →
      sym (multiply A₆ ∣ g ∘∙ suspMap 23 h ∣₂ 8 2)
      ∙ send {n = 16} (π'∘∙Hom 24 g) ∣ suspMap 23 h ∣₂ (sixteen _)

    post : (z : fst C.R) → Period 2 A₆ (fst C.post z)
    post z = T.rec (S.squash₂ _ _) (Sum.rec (λ t → cong (pos 2 ℤ[ A₆ ]·_) t ∙ rUnitℤ· A₆ (pos 2))
      (λ t → cong (pos 2 ℤ[ A₆ ]·_) t ∙ two)) (K.all z)

  module Read = A.Via test left (λ z → widen A₆ 1 3 (2 , refl) _ (post z))

abstract
  top : (x : fst A₆) → Bracket.Member x → pos 16 ℤ[ A₆ ]· x ≡ axis
  top x m = multiply A₆ x 8 2 ∙ Read.compare x m W.square Triple.square
    ∙ cong (fst test) (cong (fst attach) suspended)

  order : isInjective d → (x : fst A₆) → Bracket.Member x → Long x
  order mono x m = (multiply A₆ x 2 16 ∙ cong (pos 2 ℤ[ A₆ ]·_) (top x m) ∙ two) ,
    λ t → Given.nonzero mono (sym (top x m) ∙ t)
