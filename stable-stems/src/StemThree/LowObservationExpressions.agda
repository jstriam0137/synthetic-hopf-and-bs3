{-# OPTIONS --safe --cubical --lossy-unification #-}
module StemThree.LowObservationExpressions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr

-- At N=20 the first observation degrees are 20,21,23.
offset : ℕ → ℕ
offset 0 = 0
offset 1 = 1
offset _ = 3

first : EM.EMCoordinates
first .EM.EMCoordinates.count = 3
first .EM.EMCoordinates.degree j = 19 + suc (offset (j .fst))

module E = Gr.Expressions (Fin 3) (EM.EMCoordinates.degree first)
e1 = E.generator fzero
e2 = E.generator (fsuc fzero)
e4 = E.generator (fsuc (fsuc fzero))

r2 : E.Term 21
r2 = E.sum (E.square 1 e1) E.zero-term
r4 : E.Term 23
r4 = E.sum (E.square 2 e2) (E.sum (E.square 3 e1) E.zero-term)
r5 : E.Term 24
r5 = E.sum (E.square 1 e4) (E.sum (E.square 2 (E.square 1 e2)) (E.sum (E.square 4 e1) E.zero-term))

-- The second-stage observations have degrees 20,22,23.
r-degree : ℕ → ℕ
r-degree 0 = 20
r-degree 1 = 22
r-degree _ = 23

second : EM.EMCoordinates
second .EM.EMCoordinates.count = 3
second .EM.EMCoordinates.degree j = r-degree (j .fst)

relation : (j : Fin 3) → E.Term (suc (EM.EMCoordinates.degree second j))
relation (0 , _) = r2
relation (1 , _) = r4
relation (suc (suc _) , _) = r5

module T = Gr.Expressions (Fin 3) (EM.EMCoordinates.degree second)
third : T.Term 24
third = T.sum (T.square 1 (T.generator (fsuc (fsuc fzero))))
  (T.sum (T.square 2 (T.generator (fsuc fzero))) (T.sum (T.square 4 (T.generator fzero)) T.zero-term))
