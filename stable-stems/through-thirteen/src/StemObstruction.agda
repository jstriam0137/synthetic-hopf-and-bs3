{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StemObstruction where

-- Marked stable classes, the obstruction on Y and the full
-- thirteenth diagonal. Keep the fourteenth-stem bounds separate
-- from the integral group equivalences in the preceding stem.
open import StemDetect public
open import KappaNonzero public using (obstruction; excludes-zero; no-half)
  renaming (nonzero to κ₂-nonzero)
open import KappaIndependence public using (residues; projection; inclusion; injective; first; second)
open import DeltaNuSquare public using () renaming (nonzero to δν²-nonzero)
open import DeltaWhitehead public using (suspension)
  renaming (nonzero to square-nonzero; onto to onto-from-eight)
open import FourteenthSevenDescent public using () renaming (doubles to doubles-from-seven)

open import ThirteenBottomComplete public using (eighteen-five; nineteen-six; module Five; module Six)
open import ThirteenOctonionic public using (twenty-seven; twenty-one-eight; module OnSeven; module OnEight)

module MiddleSuspension = ThirteenOctonionic.Suspension
module DefiningSystem = KappaNonzero.For
