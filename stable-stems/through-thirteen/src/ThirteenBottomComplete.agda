{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenBottomComplete where

-- The sixth multiple desuspends. The right ν action after this
-- desuspension has period three. Hence 18 kills the whole image,
-- and on the order-eight direction its period divides two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (ν)
open import JamesBottom using (six-lifts)
open import QuaternionicImage using (E₄)
open import ThirteenFive using (A)
open import ThirteenRightNu using (pre)
open import ThirteenDeltaLift using (d₅; lift₅; period)
import TenthSuspensions as Ten
import FifthNuVanishing as V
import FifthWhiteheadNonzero
open import ThirteenLowerCharts using (P)
open import ThirteenOctonionic using (C₂)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
import SixthReflection as S

private
  abstract
    natural : (z : π' 14 (S₊∙ 4)) → fst V.E₄ (fst V.pre z) ≡ fst pre (fst E₄ z)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (suspend-composite-at 13 16 u (ν 9))

abstract
  eighteen : (x : fst (Ten.A 5)) → Period 18 A (fst pre x)
  eighteen x = T.rec (ST.squash₂ _ _) (λ { (z , p) →
    multiply A (fst pre x) 3 6 ∙ cong (pos 3 ℤ[ A ]·_)
      (sym (homPresℤ· pre x (pos 6)) ∙ cong (fst pre) (sym p) ∙ sym (natural z))
      ∙ V.zero z }) (six-lifts x)

  twice : Period 2 A d₅
  twice = sym (snd (inverse 4 9 1 2 refl) A (pos 2 ℤ[ A ]· d₅)
    (sym (multiply A d₅ 4 2) ∙ period)) ∙ GroupStr.·IdR (snd A) _
    ∙ sym (multiply A d₅ 9 2) ∙ eighteen lift₅

module Five = ThirteenLowerCharts.Five twice FifthWhiteheadNonzero.nonzero
module Six = Five.Up

eighteen-five : GroupEquiv (DirProd P C₂) A
eighteen-five = Five.eighteen-five

nineteen-six : GroupEquiv P S.A
nineteen-six = Six.nineteen-six
