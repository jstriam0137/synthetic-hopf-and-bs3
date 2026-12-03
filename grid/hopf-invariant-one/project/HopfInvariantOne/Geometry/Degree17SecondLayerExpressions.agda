{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SecondLayerExpressions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five

degree : Fin 5 → ℕ
degree = EM.EMCoordinates.degree (Five.At.L 59)
module E = Gr.Expressions (Fin 5) degree

relation2 : E.Term 61
relation2 = (E.sum (E.square 1 (E.generator fzero)) E.zero-term)

relation4 : E.Term 63
relation4 = (E.sum (E.square 2 (E.generator (fsuc fzero))) (E.sum (E.square 3 (E.generator fzero)) E.zero-term))

relation5 : E.Term 64
relation5 = (E.sum (E.square 1 (E.generator (fsuc (fsuc fzero)))) (E.sum (E.square 2 (E.square 1 (E.generator (fsuc fzero)))) (E.sum (E.square 4 (E.generator fzero)) E.zero-term)))

relation8 : E.Term 67
relation8 = (E.sum (E.square 4 (E.generator (fsuc (fsuc fzero)))) (E.sum (E.square 6 (E.generator (fsuc fzero))) (E.sum (E.square 7 (E.generator fzero)) E.zero-term)))

relation9 : E.Term 68
relation9 = (E.sum (E.square 1 (E.generator (fsuc (fsuc (fsuc fzero))))) (E.sum (E.square 4 (E.square 2 (E.square 1 (E.generator (fsuc fzero))))) (E.sum (E.square 6 (E.square 2 (E.generator fzero))) (E.sum (E.square 7 (E.generator (fsuc fzero))) (E.sum (E.square 8 (E.generator fzero)) E.zero-term)))))

relation10 : E.Term 69
relation10 = (E.sum (E.square 2 (E.generator (fsuc (fsuc (fsuc fzero))))) (E.sum (E.square 4 (E.square 2 (E.generator (fsuc (fsuc fzero))))) (E.sum (E.square 7 (E.square 2 (E.generator fzero))) (E.sum (E.square 8 (E.generator (fsuc fzero))) E.zero-term))))

relation16 : E.Term 75
relation16 = (E.sum (E.square 8 (E.generator (fsuc (fsuc (fsuc fzero))))) (E.sum (E.square 12 (E.generator (fsuc (fsuc fzero)))) (E.sum (E.square 14 (E.generator (fsuc fzero))) (E.sum (E.square 15 (E.generator fzero)) E.zero-term))))

relation17 : E.Term 76
relation17 = (E.sum (E.square 1 (E.generator (fsuc (fsuc (fsuc (fsuc fzero)))))) (E.sum (E.square 8 (E.square 4 (E.square 2 (E.square 1 (E.generator (fsuc fzero)))))) (E.sum (E.square 10 (E.square 3 (E.generator (fsuc (fsuc fzero))))) (E.sum (E.square 10 (E.square 4 (E.square 2 (E.generator fzero)))) (E.sum (E.square 11 (E.square 4 (E.generator (fsuc fzero)))) (E.sum (E.square 12 (E.square 2 (E.square 1 (E.generator (fsuc fzero))))) (E.sum (E.square 13 (E.square 3 (E.generator fzero))) (E.sum (E.square 14 (E.square 2 (E.generator fzero))) (E.sum (E.square 15 (E.generator (fsuc fzero))) (E.sum (E.square 16 (E.generator fzero)) E.zero-term))))))))))
