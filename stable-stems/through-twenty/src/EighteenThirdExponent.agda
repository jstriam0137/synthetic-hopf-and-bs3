{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdExponent where

-- The James target π₂₁(S⁵) has exponent two. Any dyadic element
-- in its kernel comes by suspension and is therefore also killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import JamesTest using (James; Agreement)
open import EighteenThirdKernel using (X; G; E; e; binary; four; module On)
open import SixteenLowCharts using (twenty-one-five)
open import SeventeenFive using (twenty-two-five)
open import SeventeenSixExact using (A₅)
open import PeriodCharts using (along)
open import KleinByKlein using (two)
import BinaryEHPKernel
import LoopCancellation
import ReflectingJamesReadout as Mark
open IsGroupHom

private
  power : (r : ℕ) → Inverse 1 (2 ^ r)
  power zero = inverse 1 1 1 0 refl
  power (suc r) = compose (inverse 1 2 1 1 refl) (power r)
  Y = π'Gr 20 (S₊∙ 5)

  abstract
    previous : (y : fst Y) → Period 2 Y y
    previous = along 2 twenty-one-five two

    incoming : (y : fst A₅) → Period 4 A₅ y
    incoming y = T.rec (S.squash₂ _ _) (λ t → along 4 t four y) twenty-two-five

    suspended : (x : fst X) → Period 2 G (fst E x)
    suspended x = subst (λ u → Period 2 G (fst E u)) (secEq (fst e) x)
      (binary (invEq (fst e) x))

  module At (h : James) (p : Agreement h) where
    module V = On h p using (module D; module J; H; c₀)
    module Q = BinaryEHPKernel.At.On (S₊∙ 2) (S₊∙ 4) h V.J.D.X.j (λ _ → refl) 18 using (module With)
    module C = LoopCancellation.For V.D.fib V.c₀ 17 V.J.twenty using (cancel)
    module M = Q.With C.cancel 2 0 incoming using (descend)

    abstract
      kernel : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer V.H x → isInIm E x
      kernel r x t z = M.descend r (power r) x z T.∣ 1π' 20 , pres1 (snd E) ∙ sym t ∣₁

      reduced : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → Period 4 G x
      reduced r x t = multiply G x 2 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , q) →
        cong (pos 2 ℤ[ G ]·_) (sym q) ∙ suspended v })
        (kernel r (pos 2 ℤ[ G ]· x)
          (sym (multiply G x (2 ^ r) 2)
            ∙ cong (λ n → pos n ℤ[ G ]· x) (Cubical.Data.Nat.·-comm (2 ^ r) 2)
            ∙ multiply G x 2 (2 ^ r) ∙ cong (pos 2 ℤ[ G ]·_) t ∙ rUnitℤ· G (pos 2))
          (homPresℤ· V.H x (pos 2) ∙ previous _))

abstract
  reduced : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → Period 4 G x
  reduced r x t = T.rec (S.squash₂ _ _) (λ p → At.reduced Mark.james p r x t) Mark.comparison
