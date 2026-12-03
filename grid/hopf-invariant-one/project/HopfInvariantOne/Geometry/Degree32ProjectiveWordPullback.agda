{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveWordPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomRed)
import HopfInvariantOne.Algebra.ProjectiveCartanExpressions as E
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (schedule)
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as G
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index
import HopfInvariantOne.Geometry.Degree16TwelveDyadicTerms as Words
import HopfInvariantOne.Geometry.Degree16UniversalDescent as D
import HopfInvariantOne.Geometry.Degree32ProjectiveOddSquares as Odd
import HopfInvariantOne.Geometry.UniversalOrdinarySquareRead as U
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.GradedSquareSpan using (SquareMap)
open SquareMap

private
  Red : ℕ → Type₀
  Red = λ n → coHomRed n ℤ/2 (D.K 16)
  red : ∀ n (is : List ℕ) → Red n → Red (E.output n is)
  red n [] u = u
  red n (i ∷ is) u = red (n + i) is (SqRed⁺ n i u)
  reduced : Index → Red 16 → Red 32
  reduced w9-4-2-1 = red 16 (schedule w9-4-2-1)
  reduced w10-4-2 = red 16 (schedule w10-4-2)
  reduced w10-5-1 = red 16 (schedule w10-5-1)
  reduced w11-4-1 = red 16 (schedule w11-4-1)
  reduced w11-5 = red 16 (schedule w11-5)
  reduced w12-3-1 = red 16 (schedule w12-3-1)
  reduced w12-4 = red 16 (schedule w12-4)
  reduced w13-2-1 = red 16 (schedule w13-2-1)
  reduced w13-3 = red 16 (schedule w13-3)
  reduced w14-2 = red 16 (schedule w14-2)
  reduced w15-1 = red 16 (schedule w15-1)
  reduced w16 = red 16 (schedule w16)
  named : ∀ w → G.Low.value w ≡ reduced w (D.root 16)
  named w9-4-2-1 = refl
  named w10-4-2 = refl
  named w10-5-1 = refl
  named w11-4-1 = refl
  named w11-5 = cong (SqRed⁺ 21 11) (sym (Odd.At.five (D.K 16) (D.root 16)))
  named w12-3-1 = refl
  named w12-4 = refl
  named w13-2-1 = refl
  named w13-3 = cong (SqRed⁺ 19 13) (sym (Odd.At.three (D.K 16) (D.root 16)))
  named w14-2 = refl
  named w15-1 = refl
  named w16 = refl

polynomial : ∀ {L} → Index → E.Expr L 16 → E.Expr L 32
polynomial w9-4-2-1 = E.expand (schedule w9-4-2-1)
polynomial w10-4-2 = E.expand (schedule w10-4-2)
polynomial w10-5-1 = E.expand (schedule w10-5-1)
polynomial w11-4-1 = E.expand (schedule w11-4-1)
polynomial w11-5 = E.expand (schedule w11-5)
polynomial w12-3-1 = E.expand (schedule w12-3-1)
polynomial w12-4 = E.expand (schedule w12-4)
polynomial w13-2-1 = E.expand (schedule w13-2-1)
polynomial w13-3 = E.expand (schedule w13-3)
polynomial w14-2 = E.expand (schedule w14-2)
polynomial w15-1 = E.expand (schedule w15-1)
polynomial w16 = E.expand (schedule w16)

module At (X L : Type₀) (label : L → X → RP.X) (f : E.Expr L 16) where
  module P = E.At X L label using (module C; apply; word; realize)
  v = P.realize f
  private
    module R = U.On.At X 16 using (eval; map; fund; fundamental)
    ρ = R.map v
    base : R.eval v 16 .fst (D.root 16) ≡ v
    base = cong (R.eval v 16 .fst) (transportRefl R.fund) ∙ R.fundamental v
    natural : (n : ℕ) (is : List ℕ) (u : Red n) → R.eval v (E.output n is) .fst (red n is u) ≡ P.apply n is (R.eval v n .fst u)
    natural n [] u = refl
    natural n (i ∷ is) u = natural (n + i) is (SqRed⁺ n i u)
      ∙ cong (P.apply (n + i) is) (ρ .commutes n i u)
    expansion : (is : List ℕ) → R.eval v (E.output 16 is) .fst (red 16 is (D.root 16))
      ≡ P.realize (E.expand is f)
    expansion is = natural 16 is (D.root 16) ∙ cong (P.apply 16 is) base ∙ P.word is f
    normalized : ∀ w → R.eval v 32 .fst (reduced w (D.root 16)) ≡ P.realize (polynomial w f)
    normalized w9-4-2-1 = expansion (schedule w9-4-2-1)
    normalized w10-4-2 = expansion (schedule w10-4-2)
    normalized w10-5-1 = expansion (schedule w10-5-1)
    normalized w11-4-1 = expansion (schedule w11-4-1)
    normalized w11-5 = expansion (schedule w11-5)
    normalized w12-3-1 = expansion (schedule w12-3-1)
    normalized w12-4 = expansion (schedule w12-4)
    normalized w13-2-1 = expansion (schedule w13-2-1)
    normalized w13-3 = expansion (schedule w13-3)
    normalized w14-2 = expansion (schedule w14-2)
    normalized w15-1 = expansion (schedule w15-1)
    normalized w16 = expansion (schedule w16)

  pullback : AbGroupHom G.G (coHomGr 32 ℤ/2 X)
  pullback = R.eval v 32
  actual : ∀ w → pullback .fst (G.Low.value w) ≡ P.realize (polynomial w f)
  actual w = cong (pullback .fst) (named w) ∙ normalized w
