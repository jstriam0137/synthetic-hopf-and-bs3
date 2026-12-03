{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualWordCofaceMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (_and_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.AdjacentCobarFactorization as Align
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Rows
import HopfInvariantOne.Algebra.NativePolynomialRowInduction as Ind
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E

merge : ∀ {n} → F.Fin n → E.Tape (suc n) → E.Tape n
merge F.zero t F.zero = t F.zero L.++ t F.one
merge F.zero t (F.suc k) = t (F.suc (F.suc k))
merge (F.suc i) t F.zero = t F.zero
merge (F.suc i) t (F.suc k) = merge i (E.tail t) k
inside : ∀ {n} → F.Fin n → F.Fin (suc (suc n))
inside i = F.suc (F.weakenFin i)

-- Every literal internal native coface, with arbitrary surrounding
-- cochains, is evaluated by composing precisely the adjacent words.
matrix : ∀ n (i : F.Fin n) (t : E.Tape (suc n)) (z : Full.C n .fst) →
  E.read (suc n) t .fst (Full.face n (inside i) .fst z) ≡ E.read n (merge i t) .fst z
matrix (suc n) F.zero t = Ind.At.on-rows (suc n) Scalars l r axes
  where
  l = compGroupHom (Full.additiveFace (suc n) F.one) (E.read (suc (suc n)) t)
  r = E.read (suc n) (merge F.zero t)
  axes : ∀ rows → l .fst (Rows.At.polynomial (suc n) rows) ≡ r .fst (Rows.At.polynomial (suc n) rows)
  axes rows = cong (l .fst) (sym X.split)
    ∙ cong (E.read (suc (suc n)) t .fst) (Cat.left-face-product 1 n F.one u v)
    ∙ E.Two.separate n t v (Full.face 1 F.one .fst u)
    ∙ cong (_and E.read n (E.tail (E.tail t)) .fst v) (E.Pair.combine (t F.zero) (t F.one) u)
    ∙ sym (E.one n (merge F.zero t) u v) ∙ cong (r .fst) X.split
    where
    module X = Rows.More n rows using (head; tail; split)
    u = Rows.At.polynomial 1 X.head
    v = Rows.At.polynomial n X.tail
matrix (suc n) (F.suc i) t = Ind.At.on-rows (suc n) Scalars l r axes
  where
  l = compGroupHom (Full.additiveFace (suc n) (inside (F.suc i))) (E.read (suc (suc n)) t)
  r = E.read (suc n) (merge (F.suc i) t)
  axes : ∀ rows → l .fst (Rows.At.polynomial (suc n) rows) ≡ r .fst (Rows.At.polynomial (suc n) rows)
  axes rows = cong (l .fst) (sym X.split)
    ∙ cong (E.read (suc (suc n)) t .fst) (Cat.right-face-product 1 n (F.weakenFin i) u v ∙ Align.At.align n u (Full.face n (inside i) .fst v))
    ∙ E.one (suc n) t u (Full.face n (inside i) .fst v)
    ∙ cong (E.single (t F.zero) .fst u and_) (matrix n i (E.tail t) v)
    ∙ sym (E.one n (merge (F.suc i) t) u v) ∙ cong (r .fst) X.split
    where
    module X = Rows.More n rows using (head; tail; split)
    u = Rows.At.polynomial 1 X.head
    v = Rows.At.polynomial n X.tail
