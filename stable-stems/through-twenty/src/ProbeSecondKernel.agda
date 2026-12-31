{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSecondKernel where

-- A degree-60 class is recovered from Sq¹, selected coefficients
-- of Sq² and the coefficient of Sq⁹. The pivot in degree 61
-- vanishes on the image of Sq¹.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open IsGroupHom

open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import BinarySubspace as Sub
import ProbeDecoder
import SingleEMBasis

open import ProbeEquationReadings using (module Selector)
import SquareWordReading

w : Word → Bool
w (6 ∷ 3 ∷ 1 ∷ []) = true
w _ = false

module Axis (e₀ : Window.Basis.Extend 50 9) (e₁ : Window.Basis.Extend 50 10)
  (e₂ : Window.Basis.Extend 50 11) (gen : Window.Basis.Generate 50 9) where
  module A = Window 50 9
  module D = ProbeDecoder.At (H A.X 60) (At.red-two A.X 60)
  module S = SquareWordReading.Over 50 9
  module Pivot = Selector 50 10 e₁ w
  row : D.Test
  row = compGroupHom (SqRed⁺Hom 60 1) Pivot.χ

  wQ7x2x1 : Word → Bool
  wQ7x2x1 (7 ∷ 2 ∷ 1 ∷ []) = true
  wQ7x2x1 _ = false
  private module Q7x2x1 = Selector 50 10 e₁ wQ7x2x1 using (reads; χ)
  c0 : D.Test
  c0 = (compGroupHom (SqRed⁺Hom 60 1) Q7x2x1.χ)
  b0 : D.Entry
  b0 = A.point (6 ∷ 2 ∷ 1 ∷ []) , c0

  wQ7x3 : Word → Bool
  wQ7x3 (7 ∷ 3 ∷ []) = true
  wQ7x3 _ = false
  private module Q7x3 = Selector 50 10 e₁ wQ7x3 using (reads; χ)
  c1 : D.Test
  c1 = (compGroupHom (SqRed⁺Hom 60 1) Q7x3.χ)
  b1 : D.Entry
  b1 = A.point (6 ∷ 3 ∷ []) , c1

  wQ8x3 : Word → Bool
  wQ8x3 (8 ∷ 3 ∷ []) = true
  wQ8x3 _ = false
  module Q8x3 = Selector 50 11 e₂ wQ8x3
  c2 : D.Test
  c2 = (compGroupHom (SqRed⁺Hom 60 2) Q8x3.χ)
  b2 : D.Entry
  b2 = A.point (7 ∷ 2 ∷ []) , c2

  wQ9x1 : Word → Bool
  wQ9x1 (9 ∷ 1 ∷ []) = true
  wQ9x1 _ = false
  private module Q9x1 = Selector 50 10 e₁ wQ9x1 using (reads; χ)
  c3 : D.Test
  c3 = (compGroupHom (SqRed⁺Hom 60 1) Q9x1.χ)
  b3 : D.Entry
  b3 = A.point (8 ∷ 1 ∷ []) , c3

  wQ9 : Word → Bool
  wQ9 (9 ∷ []) = true
  wQ9 _ = false
  private module Q9 = Selector 50 9 e₀ wQ9 using (module Reader; χ)
  c4 : D.Test
  c4 = Q9.χ
  b4 : D.Entry
  b4 = A.point (9 ∷ []) , c4

  l4 = b4 ∷ []
  l3 = b3 ∷ l4
  l2 = b2 ∷ l3
  l1 = b1 ∷ l2
  l0 = b0 ∷ l1
  value = fst b4
  rest = c4
  abstract
    annihilates : (x : fst (H A.X 60)) → fst Pivot.χ (SqRed⁺ 60 1 x) ≡ false
    annihilates = A.zero-on gen row
      (Pivot.reads 8 (1 ∷ 6 ∷ 2 ∷ 1 ∷ []) _ (S.after (6 ∷ 2 ∷ 1 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 6 ∷ 3 ∷ []) _ (S.after (6 ∷ 3 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 7 ∷ 2 ∷ []) _ (S.after (7 ∷ 2 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 8 ∷ 1 ∷ []) _ (S.after (8 ∷ 1 ∷ []) refl 1) tt ,
       Pivot.reads 8 (1 ∷ 9 ∷ []) _ (S.after (9 ∷ []) refl 1) tt , tt)

    a0 : Sub.has (D.correct l0) (fst b0)
    a0 = D.hit {s = l1} {x = fst b0} {c = c0}
        (Q7x2x1.reads 8 (1 ∷ 6 ∷ 2 ∷ 1 ∷ []) _ (S.after (6 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b0} {y = 0ₕ∙ 60} {e = b1}
        (Q7x3.reads 8 (1 ∷ 6 ∷ 2 ∷ 1 ∷ []) _ (S.after (6 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b0} {y = 0ₕ∙ 60} {e = b2}
        (Q8x3.reads 8 (2 ∷ 6 ∷ 2 ∷ 1 ∷ []) _ (S.after (6 ∷ 2 ∷ 1 ∷ []) refl 2) tt) (
      D.skip {s = l4} {x = fst b0} {y = 0ₕ∙ 60} {e = b3}
        (Q9x1.reads 8 (1 ∷ 6 ∷ 2 ∷ 1 ∷ []) _ (S.after (6 ∷ 2 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b0} {y = 0ₕ∙ 60} {e = b4}
        (Q9.Reader.compute 0 (6 ∷ 2 ∷ 1 ∷ []) tt) (
      refl)))))

    a1 : Sub.has (D.correct l0) (fst b1)
    a1 = D.skip {s = l1} {x = fst b1} {y = fst b1} {e = b0}
        (Q7x2x1.reads 8 (1 ∷ 6 ∷ 3 ∷ []) _ (S.after (6 ∷ 3 ∷ []) refl 1) tt) (
      D.hit {s = l2} {x = fst b1} {c = c1}
        (Q7x3.reads 8 (1 ∷ 6 ∷ 3 ∷ []) _ (S.after (6 ∷ 3 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b1} {y = 0ₕ∙ 60} {e = b2}
        (Q8x3.reads 8 (2 ∷ 6 ∷ 3 ∷ []) _ (S.after (6 ∷ 3 ∷ []) refl 2) tt) (
      D.skip {s = l4} {x = fst b1} {y = 0ₕ∙ 60} {e = b3}
        (Q9x1.reads 8 (1 ∷ 6 ∷ 3 ∷ []) _ (S.after (6 ∷ 3 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b1} {y = 0ₕ∙ 60} {e = b4}
        (Q9.Reader.compute 0 (6 ∷ 3 ∷ []) tt) (
      refl)))))

    a2 : Sub.has (D.correct l0) (fst b2)
    a2 = D.skip {s = l1} {x = fst b2} {y = fst b2} {e = b0}
        (Q7x2x1.reads 8 (1 ∷ 7 ∷ 2 ∷ []) _ (S.after (7 ∷ 2 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b2} {y = fst b2} {e = b1}
        (Q7x3.reads 8 (1 ∷ 7 ∷ 2 ∷ []) _ (S.after (7 ∷ 2 ∷ []) refl 1) tt) (
      D.hit {s = l3} {x = fst b2} {c = c2}
        (Q8x3.reads 8 (2 ∷ 7 ∷ 2 ∷ []) _ (S.after (7 ∷ 2 ∷ []) refl 2) tt) (
      D.skip {s = l4} {x = fst b2} {y = 0ₕ∙ 60} {e = b3}
        (Q9x1.reads 8 (1 ∷ 7 ∷ 2 ∷ []) _ (S.after (7 ∷ 2 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b2} {y = 0ₕ∙ 60} {e = b4}
        (Q9.Reader.compute 0 (7 ∷ 2 ∷ []) tt) (
      refl)))))

    a3 : Sub.has (D.correct l0) (fst b3)
    a3 = D.skip {s = l1} {x = fst b3} {y = fst b3} {e = b0}
        (Q7x2x1.reads 8 (1 ∷ 8 ∷ 1 ∷ []) _ (S.after (8 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b3} {y = fst b3} {e = b1}
        (Q7x3.reads 8 (1 ∷ 8 ∷ 1 ∷ []) _ (S.after (8 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b3} {y = fst b3} {e = b2}
        (Q8x3.reads 8 (2 ∷ 8 ∷ 1 ∷ []) _ (S.after (8 ∷ 1 ∷ []) refl 2) tt) (
      D.hit {s = l4} {x = fst b3} {c = c3}
        (Q9x1.reads 8 (1 ∷ 8 ∷ 1 ∷ []) _ (S.after (8 ∷ 1 ∷ []) refl 1) tt) (
      D.skip {s = []} {x = fst b3} {y = 0ₕ∙ 60} {e = b4}
        (Q9.Reader.compute 0 (8 ∷ 1 ∷ []) tt) (
      refl)))))

    a4 : Sub.has (D.correct l0) (fst b4)
    a4 = D.skip {s = l1} {x = fst b4} {y = fst b4} {e = b0}
        (Q7x2x1.reads 8 (1 ∷ 9 ∷ []) _ (S.after (9 ∷ []) refl 1) tt) (
      D.skip {s = l2} {x = fst b4} {y = fst b4} {e = b1}
        (Q7x3.reads 8 (1 ∷ 9 ∷ []) _ (S.after (9 ∷ []) refl 1) tt) (
      D.skip {s = l3} {x = fst b4} {y = fst b4} {e = b2}
        (Q8x3.reads 8 (2 ∷ 9 ∷ []) _ (S.after (9 ∷ []) refl 2) tt) (
      D.skip {s = l4} {x = fst b4} {y = fst b4} {e = b3}
        (Q9x1.reads 8 (1 ∷ 9 ∷ []) _ (S.after (9 ∷ []) refl 1) tt) (
      D.hit {s = []} {x = fst b4} {c = c4}
        (Q9.Reader.compute 0 (9 ∷ []) tt) (
      refl)))))

    recover : (x : fst (H A.X 60)) → fst (D.decode l0) x ≡ x
    recover = A.all gen (Sub.has (D.correct l0)) (Sub.prop (D.correct l0))
      (Sub.base (D.correct l0)) (Sub.add (D.correct l0))
      (a0 , a1 , a2 , a3 , a4 , tt)

    determine : (x : fst (H A.X 60)) → SqRed⁺ 60 1 x ≡ 0ₕ∙ 61 →
      fst Q8x3.χ (SqRed⁺ 60 2 x) ≡ false →
      x ≡ D.scale value (fst rest x)
    determine x u t0 = sym (recover x) ∙
      D.skip {s = l1} {x = x} {y = D.scale value (fst rest x)} {e = b0}
        (cong (fst Q7x2x1.χ) u ∙ pres1 (snd Q7x2x1.χ)) (
      D.skip {s = l2} {x = x} {y = D.scale value (fst rest x)} {e = b1}
        (cong (fst Q7x3.χ) u ∙ pres1 (snd Q7x3.χ)) (
      D.skip {s = l3} {x = x} {y = D.scale value (fst rest x)} {e = b2}
        (t0) (
      D.skip {s = l4} {x = x} {y = D.scale value (fst rest x)} {e = b3}
        (cong (fst Q9x1.χ) u ∙ pres1 (snd Q9x1.χ)) (
      D.A.+IdR _))))

module Certified = Axis (SingleEMBasis.Window.extend 50 9 (41 , refl))
  (SingleEMBasis.Window.extend 50 10 (40 , refl))
  (SingleEMBasis.Window.extend 50 11 (39 , refl))
  (SingleEMBasis.Window.generate 50 9 (41 , refl))
