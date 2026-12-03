{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdExpression where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.FiniteEMTower as EM

shift : ℕ → ℕ
shift 0 = 60
shift 1 = 62
shift 2 = 63
shift 3 = 66
shift 4 = 67
shift 5 = 68
shift 6 = 74
shift (suc (suc (suc (suc (suc (suc (suc n))))))) = 75

coordinates : EM.EMCoordinates
coordinates .EM.EMCoordinates.count = 8
coordinates .EM.EMCoordinates.degree j = shift (j .fst)

module E = Gr.Expressions (Fin 8) (EM.EMCoordinates.degree coordinates)

summand0 : E.Term 75
summand0 = (E.square 1 (E.generator (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))

summand1 : E.Term 75
summand1 = (E.square 4 (E.square 2 (E.square 1 (E.generator (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))

summand2 : E.Term 75
summand2 = (E.square 6 (E.square 2 (E.generator (fsuc (fsuc (fsuc (fsuc fzero)))))))

summand3 : E.Term 75
summand3 = (E.square 6 (E.square 3 (E.generator (fsuc (fsuc (fsuc fzero))))))

summand4 : E.Term 75
summand4 = (E.square 7 (E.generator (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))

summand5 : E.Term 75
summand5 = (E.square 8 (E.generator (fsuc (fsuc (fsuc (fsuc fzero))))))

summand6 : E.Term 75
summand6 = (E.square 8 (E.square 3 (E.square 1 (E.generator (fsuc (fsuc fzero))))))

summand7 : E.Term 75
summand7 = (E.square 8 (E.square 4 (E.generator (fsuc (fsuc fzero)))))

summand8 : E.Term 75
summand8 = (E.square 9 (E.generator (fsuc (fsuc (fsuc fzero)))))

summand9 : E.Term 75
summand9 = (E.square 10 (E.square 5 (E.generator fzero)))

summand10 : E.Term 75
summand10 = (E.square 12 (E.generator (fsuc (fsuc fzero))))

summand11 : E.Term 75
summand11 = (E.square 15 (E.generator fzero))

third : E.Term 75
third = (E.sum summand0 (E.sum summand1 (E.sum summand2 (E.sum summand3 (E.sum summand4 (E.sum summand5 (E.sum summand6 (E.sum summand7 (E.sum summand8 (E.sum summand9 (E.sum summand10 (E.sum summand11 E.zero-term))))))))))))
