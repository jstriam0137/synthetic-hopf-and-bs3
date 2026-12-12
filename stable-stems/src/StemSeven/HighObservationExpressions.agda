{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowObservationExpressions for the seventh stem.
module StemSeven.HighObservationExpressions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr

-- At N=20 the first observation degrees are 20,21,23,27.
offset : ℕ → ℕ
offset 0 = 0
offset 1 = 1
offset 2 = 3
offset _ = 7

first : EM.EMCoordinates
first .EM.EMCoordinates.count = 4
first .EM.EMCoordinates.degree j = 19 + suc (offset (j .fst))

module E = Gr.Expressions (Fin 4) (EM.EMCoordinates.degree first)
e1 = E.generator fzero
e2 = E.generator (fsuc fzero)
e4 = E.generator (fsuc (fsuc fzero))

i₈ : Fin 4
i₈ = fsuc (fsuc (fsuc fzero))
e8 = E.generator i₈

r2 : E.Term 21
r2 = E.sum (E.square 1 e1) E.zero-term
r4 : E.Term 23
r4 = E.sum (E.square 2 e2) (E.sum (E.square 3 e1) E.zero-term)
r5 : E.Term 24
r5 = E.sum (E.square 1 e4) (E.sum (E.square 2 (E.square 1 e2)) (E.sum (E.square 4 e1) E.zero-term))

r9 : E.Term 28
r9 = E.sum (E.square 1 e8)
    (E.sum (E.square 4 (E.square 1 e4))
    (E.sum (E.square 8 e1)
    (E.sum (E.square 7 e2) E.zero-term)))

-- The second-stage observations have degrees 20,22,23,27.
r-degree : ℕ → ℕ
r-degree 0 = 20
r-degree 1 = 22
r-degree 2 = 23
r-degree _ = 27

second : EM.EMCoordinates
second .EM.EMCoordinates.count = 4
second .EM.EMCoordinates.degree j = r-degree (j .fst)

relation : (j : Fin 4) → E.Term (suc (EM.EMCoordinates.degree second j))
relation (0 , _) = r2
relation (1 , _) = r4
relation (2 , _) = r5
relation (suc (suc (suc _)) , _) = r9

module T = Gr.Expressions (Fin 4) (EM.EMCoordinates.degree second)
third : T.Term 28
third = T.sum (T.square 1 (T.generator i₈))
  (T.sum (T.square 5 (T.generator (fsuc (fsuc fzero))))
  (T.sum (T.square 4 (T.square 2 (T.generator (fsuc fzero))))
  (T.sum (T.square 8 (T.generator fzero))
  (T.sum (T.square 6 (T.square 2 (T.generator fzero))) T.zero-term))))
