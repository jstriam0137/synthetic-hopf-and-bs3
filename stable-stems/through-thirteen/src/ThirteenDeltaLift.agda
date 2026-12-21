{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenDeltaLift where

-- The order-eight direction 3δν in the tenth stem lifts uniquely
-- through the two suspensions from S⁵. Composing that specific
-- lift with ν gives elements on S⁵ and S⁶ above δν².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (module At; inverse)
open import StemSeven.Projection using (D₇)
open import LowProducts using (ν; ν²; ν·ν; module StableRight)
open import HopfLiftDesuspension using (suspend-composite-at)
open import OctonionicSquare using (δ; module Tenth)
open import StableStems.Range using (module Stem)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; onto-seven)
open import JamesOddLower using (triple-kernel)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₅)
open import SixthReflection using (E₆)
open import ThirteenSeven using (A₇; two)
open import ThirteenBinary using (δν²; bottom)
import ThirteenFive as Five
import SixthReflection as Six
import TenthCyclic
import ThirteenRightNu as N
import SixthKernelHalf as H
open S using (∣_∣₂)
open IsGroupHom

private
  module Map = At (π'-comm 13 {A = S₊∙ 5}) (π'-comm 15 {A = S₊∙ 7}) to-seven 8
  module Transfer = Map.Kernel 3 (inverse 8 3 3 1 refl) triple-kernel
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd (A 7))
  e = TenthCyclic.Seven.kernel
  into = fst (fst e)
  power = Tenth.X.bottom
  g = pos 3 ℤ[ A 7 ]· power
  pre = StableRight.precompose 3 12 (ν 12) (S₊∙ 7)

  transfer : GroupEquiv Map.X.group Map.Y.group
  transfer = Transfer.Cover.equivalence 1 (inverse 8 1 1 0 refl) λ y →
    T.map (λ { (x , q) → x , q ∙ sym (Y.·IdR y) }) (onto-seven y)

  abstract
    eight : Period 8 (A 7) g
    eight = cong (pos 8 ℤ[ A 7 ]·_) (sym (Y.·IdR g)) ∙ cong fst
      (sym (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 8)) ∙ pres1 (snd e))

    value : fst pre power ≡ δν²
    value = step δ
      where
      step : (d : fst D₇) → fst pre (S.map (_∘∙ ν 9) d) ≡ S.map (_∘∙ Stem.suspend 6 ν² 6) d
      step = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (∘∙-assoc f (ν 9) (ν 12)) ∙ cong (S.map (f ∘∙_)) (ν·ν 6)

    marked : fst pre g ≡ δν²
    marked = homPresℤ· pre power (pos 3) ∙ cong (pos 3 ℤ[ A₇ ]·_) value
      ∙ cong (δν² X.·_) (two δν² bottom) ∙ X.·IdR δν²

lift₅ : fst (A 5)
lift₅ = fst (invEq (fst transfer) (g , eight))

d₅ : fst Five.A
d₅ = fst N.pre lift₅

d₆ : fst Six.A
d₆ = fst E₅ d₅

abstract
  lifts : fst to-seven lift₅ ≡ pos 3 ℤ[ A 7 ]· Tenth.X.bottom
  lifts = cong fst (secEq (fst transfer) (g , eight))

  lift-period : Period 8 (A 5) lift₅
  lift-period = snd (invEq (fst transfer) (g , eight))

  period : Period 8 Five.A d₅
  period = send {n = 8} N.pre lift₅ lift-period

  six : d₆ ≡ fst H.by-ν (fst TenthDescent.E₅ lift₅)
  six = natural lift₅
    where
    natural : (v : fst (A 5)) → fst E₅ (fst N.pre v) ≡ fst H.by-ν (fst TenthDescent.E₅ v)
    natural = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong ∣_∣₂ (suspend-composite-at 14 17 f (ν 10))

  seven : fst E₆ d₆ ≡ δν²
  seven = cong (fst E₆) six ∙ natural (fst TenthDescent.E₅ lift₅) ∙ cong (fst pre) lifts ∙ marked
    where
    natural : (v : fst (A 6)) → fst E₆ (fst H.by-ν v) ≡ fst pre (fst TenthDescent.E₆ v)
    natural = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong ∣_∣₂ (suspend-composite-at 15 18 f (ν 11))

  killed : isInKer Five.stabilize d₅
  killed = cong (fst ThirteenSeven.stabilize) seven ∙ bottom
