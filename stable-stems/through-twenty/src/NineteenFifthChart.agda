{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenFifthChart where

-- E₅ lifts the canonical central involution of the Whitehead line.
-- Together with any class of order eight after E² it is a basis.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicScale using (doubles)
open import BinaryAscent using (Lower)
open import KernelLabels using (widen)
open import CyclicDyadicPair using (Independent)
open import NineteenSixExact using (A₅; A₆; c₅; c₆; E₅; H)
open import NineteenSixBound using (E₆)
open import NineteenSixKernel using (kernel)
open import NineteenSixOrder using (Long; Exponent)
open import NineteenLowUpper using (A₇; c₇)
open import NineteenSquareLine using (first)
import NineteenSixOrder as Order
import NineteenSixSaturation
import NineteenLowUpper
import DyadicPairAtLevel
import SixJames
open IsGroupHom

open import NineteenSixChart using (E²; Short)
import NineteenSixMidpoint as Mid
import Cubical.Homotopy.Group.Base
import BinaryPairChart

Five = Torsion.group A₅ c₅ 8
Model = C 8 ⊕ C 2

module From (e : GroupEquiv Model (Torsion.group A₇ c₇ 8)) (period : Exponent)
    (mono : isInjective E₅) (low : Lower {A₅} 16 c₅) where
  private
    module Upper = NineteenLowUpper.From e period
    module M = Mid.Given (NineteenSixSaturation.monic mono low Upper.seven)
    module V = Mid.Lift mono
  open V public using (z; choice)
  abstract
    nonzero : ¬ (z ≡ Cubical.Homotopy.Group.Base.1π' 24)
    nonzero t = M.nonzero (sym (snd choice) ∙ cong (fst E₅) t ∙ pres1 (snd E₅))

    zero : isInKer E² z
    zero = cong (fst E₆) (snd choice) ∙ Mid.off

  module For (v : fst A₅) (u : Short v) where
    private
      abstract
        big : ¬ Period 4 A₅ v
        big t = snd u (send {n = 4} E² v t)
        separate : ¬ (pos 4 ℤ[ A₅ ]· v ≡ z)
        separate q = snd u (sym (homPresℤ· E² v (pos 4)) ∙ cong (fst E²) q ∙ zero)

    open BinaryPairChart.EightTwo c₅ (Upper.five kernel mono) v z (fst u) V.period
      big nonzero separate public using (chart; second; exponent) renaming (first to initial)

  module Given (long : T.∥ Σ[ v ∈ fst A₅ ] Short v ∥₁) where
    abstract
      chart : T.∥ GroupEquiv Model Five ∥₁
      chart = T.map (λ { (v , t) → For.chart v t }) long

      period-five : (k : ℕ) (x : fst A₅) → Period (2 ^ k) A₅ x → Period 8 A₅ x
      period-five k x t = T.rec (S.squash₂ _ _) (λ { (v , u) →
        For.exponent v u (x , T.∣ k , doubles A₅ k x ∙ t ∣₁) }) long
