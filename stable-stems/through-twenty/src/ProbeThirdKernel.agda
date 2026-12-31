{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeThirdKernel where

-- A degree-60 class is recovered from Sq¹, selected coefficients
-- of Sq² and the coefficient of Sq⁹ Sq³. The pivot in degree 61
-- vanishes on the image of Sq¹.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import SteenrodCoefficient using (module Window; module B)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import BinarySubspace as Sub
import ProbeDecoder
import SingleEMBasis

open import ProbeEquationReadings using (module Selector)
import SquareWordReading

w : Word → Bool
w (10 ∷ 3 ∷ []) = true
w _ = false

module Axis (e₀ : Window.Basis.Extend 47 12) (e₁ : Window.Basis.Extend 47 13)
  (e₂ : Window.Basis.Extend 47 14) (gen : Window.Basis.Generate 47 12) where
  module A = Window 47 12
  module D = ProbeDecoder.At (H A.X 60) (At.red-two A.X 60)
  module S = SquareWordReading.Over 47 12
  module Pivot = Selector 47 13 e₁ w
  row : D.Test
  row = compGroupHom (SqRed⁺Hom 60 1) Pivot.χ

  wQ9x3x1 : Word → Bool
  wQ9x3x1 (9 ∷ 3 ∷ 1 ∷ []) = true
  wQ9x3x1 _ = false
  private module Q9x3x1 = Selector 47 13 e₁ wQ9x3x1 using (reads; χ)
  c0 : D.Test
  c0 = (compGroupHom (SqRed⁺Hom 60 1) Q9x3x1.χ)
  b0 : D.Entry
  b0 = A.point (8 ∷ 3 ∷ 1 ∷ []) , c0

  wQ9x4 : Word → Bool
  wQ9x4 (9 ∷ 4 ∷ []) = true
  wQ9x4 _ = false
  private module Q9x4 = Selector 47 13 e₁ wQ9x4 using (reads; χ)
  c1 : D.Test
  c1 = (compGroupHom (SqRed⁺Hom 60 1) Q9x4.χ)
  b1 : D.Entry
  b1 = A.point (8 ∷ 4 ∷ []) , c1

  wQ10x3x1 : Word → Bool
  wQ10x3x1 (10 ∷ 3 ∷ 1 ∷ []) = true
  wQ10x3x1 _ = false
  module Q10x3x1 = Selector 47 14 e₂ wQ10x3x1
  c2 : D.Test
  c2 = addGroupHom (H A.X 60) Scalars (compGroupHom (SqRed⁺Hom 60 1) Q9x3x1.χ) (compGroupHom (SqRed⁺Hom 60 2) Q10x3x1.χ)
  b2 : D.Entry
  b2 = A.point (9 ∷ 2 ∷ 1 ∷ []) , c2

  wQ9x3 : Word → Bool
  wQ9x3 (9 ∷ 3 ∷ []) = true
  wQ9x3 _ = false
  module Q9x3 = Selector 47 12 e₀ wQ9x3 using (module Reader; χ)
  c3 : D.Test
  c3 = Q9x3.χ
  b3 : D.Entry
  b3 = A.point (9 ∷ 3 ∷ []) , c3

  wQ11x2 : Word → Bool
  wQ11x2 (11 ∷ 2 ∷ []) = true
  wQ11x2 _ = false
  private module Q11x2 = Selector 47 13 e₁ wQ11x2 using (reads; χ)
  c4 : D.Test
  c4 = (compGroupHom (SqRed⁺Hom 60 1) Q11x2.χ)
  b4 : D.Entry
  b4 = A.point (10 ∷ 2 ∷ []) , c4

  wQ13 : Word → Bool
  wQ13 (13 ∷ []) = true
  wQ13 _ = false
  private module Q13 = Selector 47 13 e₁ wQ13 using (reads; χ)
  wQ13x1 : Word → Bool
  wQ13x1 (13 ∷ 1 ∷ []) = true
  wQ13x1 _ = false
  module Q13x1 = Selector 47 14 e₂ wQ13x1
  c5 : D.Test
  c5 = addGroupHom (H A.X 60) Scalars (compGroupHom (SqRed⁺Hom 60 1) Q13.χ) (compGroupHom (SqRed⁺Hom 60 2) Q13x1.χ)
  b5 : D.Entry
  b5 = A.point (11 ∷ 1 ∷ []) , c5

  c6 : D.Test
  c6 = (compGroupHom (SqRed⁺Hom 60 1) Q13.χ)
  b6 : D.Entry
  b6 = A.point (12 ∷ []) , c6

  l6 = b3 ∷ []
  l5 = b6 ∷ l6
  l4 = b5 ∷ l5
  l3 = b4 ∷ l4
  l2 = b2 ∷ l3
  l1 = b1 ∷ l2
  l0 = b0 ∷ l1
  value = fst b3
  rest = c3
  abstract
    annihilates : (x : fst (H A.X 60)) → fst Pivot.χ (SqRed⁺ 60 1 x) ≡ false
    annihilates = A.zero-on gen row
      (Pivot.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt , tt)

    a0 : Sub.has (D.correct l0) (fst b0)
    a0 = D.hit {s = l1} {x = fst b0} {c = c0}
        (Q9x3x1.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b0} {y = 0ₕ∙ 60} {e = b1}
        (Q9x4.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b0} {y = 0ₕ∙ 60} {e = b2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 2) tt)) (
      D.skip {s = l4} {x = fst b0} {y = 0ₕ∙ 60} {e = b4}
        (Q11x2.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l5} {x = fst b0} {y = 0ₕ∙ 60} {e = b5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 2) tt)) (
      D.skip {s = l6} {x = fst b0} {y = 0ₕ∙ 60} {e = b6}
        (Q13.reads 8 (1 ∷ 8 ∷ 3 ∷ 1 ∷ []) _ (S.after (8 ∷ 3 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b0} {y = 0ₕ∙ 60} {e = b3}
        (Q9x3.Reader.compute 0 (8 ∷ 3 ∷ 1 ∷ []) tt) (
      refl)))))))

    a1 : Sub.has (D.correct l0) (fst b1)
    a1 = D.skip {s = l1} {x = fst b1} {y = fst b1} {e = b0}
        (Q9x3x1.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt) (
      D.hit {s = l2} {x = fst b1} {c = c1}
        (Q9x4.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b1} {y = 0ₕ∙ 60} {e = b2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 2) tt)) (
      D.skip {s = l4} {x = fst b1} {y = 0ₕ∙ 60} {e = b4}
        (Q11x2.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt) (
      D.skip {s = l5} {x = fst b1} {y = 0ₕ∙ 60} {e = b5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 2) tt)) (
      D.skip {s = l6} {x = fst b1} {y = 0ₕ∙ 60} {e = b6}
        (Q13.reads 8 (1 ∷ 8 ∷ 4 ∷ []) _ (S.after (8 ∷ 4 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b1} {y = 0ₕ∙ 60} {e = b3}
        (Q9x3.Reader.compute 0 (8 ∷ 4 ∷ []) tt) (
      refl)))))))

    a2 : Sub.has (D.correct l0) (fst b2)
    a2 = D.skip {s = l1} {x = fst b2} {y = fst b2} {e = b0}
        (Q9x3x1.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b2} {y = fst b2} {e = b1}
        (Q9x4.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.hit {s = l3} {x = fst b2} {c = c2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 2) tt)) (
      D.skip {s = l4} {x = fst b2} {y = 0ₕ∙ 60} {e = b4}
        (Q11x2.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l5} {x = fst b2} {y = 0ₕ∙ 60} {e = b5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 2) tt)) (
      D.skip {s = l6} {x = fst b2} {y = 0ₕ∙ 60} {e = b6}
        (Q13.reads 8 (1 ∷ 9 ∷ 2 ∷ 1 ∷ []) _ (S.after (9 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b2} {y = 0ₕ∙ 60} {e = b3}
        (Q9x3.Reader.compute 0 (9 ∷ 2 ∷ 1 ∷ []) tt) (
      refl)))))))

    a3 : Sub.has (D.correct l0) (fst b3)
    a3 = D.skip {s = l1} {x = fst b3} {y = fst b3} {e = b0}
        (Q9x3x1.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b3} {y = fst b3} {e = b1}
        (Q9x4.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b3} {y = fst b3} {e = b2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 2) tt)) (
      D.skip {s = l4} {x = fst b3} {y = fst b3} {e = b4}
        (Q11x2.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt) (
      D.skip {s = l5} {x = fst b3} {y = fst b3} {e = b5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 2) tt)) (
      D.skip {s = l6} {x = fst b3} {y = fst b3} {e = b6}
        (Q13.reads 8 (1 ∷ 9 ∷ 3 ∷ []) _ (S.after (9 ∷ 3 ∷ []) refl 1) tt) (
      D.hit {s = []} {x = fst b3} {c = c3}
        (Q9x3.Reader.compute 0 (9 ∷ 3 ∷ []) tt) (
      refl)))))))

    a4 : Sub.has (D.correct l0) (fst b4)
    a4 = D.skip {s = l1} {x = fst b4} {y = fst b4} {e = b0}
        (Q9x3x1.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b4} {y = fst b4} {e = b1}
        (Q9x4.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b4} {y = fst b4} {e = b2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 2) tt)) (
      D.hit {s = l4} {x = fst b4} {c = c4}
        (Q11x2.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt) (
      D.skip {s = l5} {x = fst b4} {y = 0ₕ∙ 60} {e = b5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 2) tt)) (
      D.skip {s = l6} {x = fst b4} {y = 0ₕ∙ 60} {e = b6}
        (Q13.reads 8 (1 ∷ 10 ∷ 2 ∷ []) _ (S.after (10 ∷ 2 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b4} {y = 0ₕ∙ 60} {e = b3}
        (Q9x3.Reader.compute 0 (10 ∷ 2 ∷ []) tt) (
      refl)))))))

    a5 : Sub.has (D.correct l0) (fst b5)
    a5 = D.skip {s = l1} {x = fst b5} {y = fst b5} {e = b0}
        (Q9x3x1.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b5} {y = fst b5} {e = b1}
        (Q9x4.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b5} {y = fst b5} {e = b2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 2) tt)) (
      D.skip {s = l4} {x = fst b5} {y = fst b5} {e = b4}
        (Q11x2.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt) (
      D.hit {s = l5} {x = fst b5} {c = c5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 2) tt)) (
      D.skip {s = l6} {x = fst b5} {y = 0ₕ∙ 60} {e = b6}
        (Q13.reads 8 (1 ∷ 11 ∷ 1 ∷ []) _ (S.after (11 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b5} {y = 0ₕ∙ 60} {e = b3}
        (Q9x3.Reader.compute 0 (11 ∷ 1 ∷ []) tt) (
      refl)))))))

    a6 : Sub.has (D.correct l0) (fst b6)
    a6 = D.skip {s = l1} {x = fst b6} {y = fst b6} {e = b0}
        (Q9x3x1.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b6} {y = fst b6} {e = b1}
        (Q9x4.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b6} {y = fst b6} {e = b2}
        (cong₂ B._+_ (Q9x3x1.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt) (Q10x3x1.reads 8 (2 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 2) tt)) (
      D.skip {s = l4} {x = fst b6} {y = fst b6} {e = b4}
        (Q11x2.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt) (
      D.skip {s = l5} {x = fst b6} {y = fst b6} {e = b5}
        (cong₂ B._+_ (Q13.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt) (Q13x1.reads 8 (2 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 2) tt)) (
      D.hit {s = l6} {x = fst b6} {c = c6}
        (Q13.reads 8 (1 ∷ 12 ∷ []) _ (S.after (12 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b6} {y = 0ₕ∙ 60} {e = b3}
        (Q9x3.Reader.compute 0 (12 ∷ []) tt) (
      refl)))))))

    recover : (x : fst (H A.X 60)) → fst (D.decode l0) x ≡ x
    recover = A.all gen (Sub.has (D.correct l0)) (Sub.prop (D.correct l0))
      (Sub.base (D.correct l0)) (Sub.add (D.correct l0))
      (a0 , a1 , a2 , a3 , a4 , a5 , a6 , tt)

    determine : (x : fst (H A.X 60)) → SqRed⁺ 60 1 x ≡ 0ₕ∙ 61 →
      fst Q10x3x1.χ (SqRed⁺ 60 2 x) ≡ false →
      fst Q13x1.χ (SqRed⁺ 60 2 x) ≡ false →
      x ≡ D.scale value (fst rest x)
    determine x u t0 t1 = sym (recover x) ∙
      D.skip {s = l1} {x = x} {y = D.scale value (fst rest x)} {e = b0}
        (cong (fst Q9x3x1.χ) u ∙ pres1 (snd Q9x3x1.χ)) (
      D.skip {s = l2} {x = x} {y = D.scale value (fst rest x)} {e = b1}
        (cong (fst Q9x4.χ) u ∙ pres1 (snd Q9x4.χ)) (
      D.skip {s = l3} {x = x} {y = D.scale value (fst rest x)} {e = b2}
        (cong₂ B._+_ (cong (fst Q9x3x1.χ) u ∙ pres1 (snd Q9x3x1.χ)) t0) (
      D.skip {s = l4} {x = x} {y = D.scale value (fst rest x)} {e = b4}
        (cong (fst Q11x2.χ) u ∙ pres1 (snd Q11x2.χ)) (
      D.skip {s = l5} {x = x} {y = D.scale value (fst rest x)} {e = b5}
        (cong₂ B._+_ (cong (fst Q13.χ) u ∙ pres1 (snd Q13.χ)) t1) (
      D.skip {s = l6} {x = x} {y = D.scale value (fst rest x)} {e = b6}
        (cong (fst Q13.χ) u ∙ pres1 (snd Q13.χ)) (
      D.A.+IdR _))))))

module Certified = Axis (SingleEMBasis.Window.extend 47 12 (35 , refl))
  (SingleEMBasis.Window.extend 47 13 (34 , refl))
  (SingleEMBasis.Window.extend 47 14 (33 , refl))
  (SingleEMBasis.Window.generate 47 12 (35 , refl))
