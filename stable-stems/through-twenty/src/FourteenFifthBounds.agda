{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFifthBounds where

-- The two unstable generating families are Eπ₁₈(S⁴) and π₁₆(S⁵) α₁.
-- Their exponents divide 30 and 3. Comparison with S⁹ removes 5.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspensionComposition using (iterate)
open import FourteenOddDouble using (A₅; A₆; A₇; E₅; E₆; E⁴; division)
open import FourteenthDescent using (A₉)
open import FourteenFifthBinary using (bottom)
open import RimCubicWitness using (right)
open import RimAttachingLift using (b)
open import TorsionDrop using (Bound)
open import FourteenStable using (exponent)
import FourteenOddDouble as O
import RimCubicDescent
import BetaOne as B
import FourteenthFiveDescent
import FourteenthSixDescent
open S using (∣_∣₂)

private
  module L = O.Stable exponent
  scale = Torsion.scale A₅ (π'-comm 17 {A = S₊∙ 5}) 30
  X = π'Gr 18 (S₊∙ 16)
  β = fst (iterate 15 12 3) ∣ b ∣₂

  abstract
    right-three : (v : π' 16 (S₊∙ 5)) → Period 3 A₅ (fst right v)
    right-three = S.elim (λ _ → S.isSetPathImplicit) λ u →
      send {n = 3} (π'∘∙Hom 18 u) β (send {n = 3} (iterate 15 12 3) ∣ b ∣₂ (B.three 8))

    right-order : (v : π' 16 (S₊∙ 5)) → isInKer scale (fst right v)
    right-order v = multiply A₅ (fst right v) 10 3
      ∙ cong (pos 10 ℤ[ A₅ ]·_) (right-three v) ∙ rUnitℤ· A₅ (pos 10)

    thirty : Bound 30 A₅
    thirty = RimCubicDescent.By.descent scale bottom right-order

abstract
  nine : Bound 64 A₉
  nine = L.nine

  five : Bound 6 A₅
  five = TorsionDrop.remove E⁴ 5 6 64 (inverse 5 64 4 51 refl)
    (inverse 5 6 1 1 refl) division nine thirty

  six : Bound 12 A₆
  six = TorsionDrop.raise E₅ 6 2 five FourteenthFiveDescent.doubled

  seven : Bound 72 A₇
  seven = TorsionDrop.raise E₆ 12 6 six FourteenthSixDescent.six
