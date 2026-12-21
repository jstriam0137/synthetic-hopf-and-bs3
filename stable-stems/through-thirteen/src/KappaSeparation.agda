{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaSeparation where

-- The second cofiber has cells in dimensions 26, 30 and 32. Its
-- top projection reads twice the identity. A mod-two Sq⁸Sq⁸ test
-- therefore separates every value of the fourfold bracket from σ².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonNu using (ν₂₆)
open import EpsilonBracket using (Representative; module On)
open import KappaConstruction using (Kappa; Member)
open import KappaMark using (κ₂; project; ModTwo; detects)
open import KappaProductsExact using (epsilon-zero)
import FourfoldFactor
import ShuffleCohomology
import SigmaIndivisible
import MarkedSigmaSquare as SquareMark

private
  module For (w : Representative) where
    module J = FourfoldFactor.For (raise 17 9 8 (fst w)) ν₂₆ (η 26) (degree 29 2)
    module V = On.Four w
    abstract
      excludes : (c : V.System) → ¬ (SquareMark.class 2 ≡ V.value c)
      excludes (p , q , r , s , t) eq = SigmaIndivisible.no-factor A.a A.U
        (C.kill A.a (cong fst A.projects)) C.eighteen C.nineteen C.twenty-one C.twenty-five
        (eq ∙ A.factor (epsilon-zero w))
        where
        module A = J.At p q r s t
        module C = ShuffleCohomology.Next ν₂₆ (J.J p q r)

    abstract
      outside : ¬ (V.Member (SquareMark.class 2))
      outside = T.rec isProp⊥ λ { (c , e) → excludes c (sym e) }

σ²₂ : ModTwo
σ²₂ = project SquareMark.value

abstract
  high : ¬ (Member (SquareMark.class 2))
  high = T.rec isProp⊥ λ { (w , t) → For.outside w t }

  outside : ¬ (Kappa SquareMark.value)
  outside t = high (subst Member (SquareMark.stabilizes 2) t)

  separate : ¬ (κ₂ ≡ σ²₂)
  separate e = outside (transport (sym (detects SquareMark.value)) (sym e))
