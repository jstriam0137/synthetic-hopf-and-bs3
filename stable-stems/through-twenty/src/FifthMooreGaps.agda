{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthMooreGaps where

-- Five suspensions put the incidence-five pair in the excision
-- range for stems 10 and 11. All three adjacent sphere groups
-- have exponent prime to five.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C; K; module All)
open import RimProjection using (complete)
open import PeriodCharts using (along; both; period)
open import RelativeMultiple using (Killed)
import TenthComplete
import MooreCyclic
import MooreGap

module Five = MooreCyclic.Model 12 5
private
  module A = MooreGap.At 12 5 21 (3 , refl) (2 , refl) (3 , refl) (2 , refl) using (gap)
  module B = MooreGap.At 12 5 22 (2 , refl) (1 , refl) (2 , refl) (1 , refl) using (gap)
  module U = All complete using (eleven; nine)

  abstract
    nine : Killed 2 (π'Gr 22 (S₊∙ 14))
    nine = along 2 (U.nine 3)
      (both {C 2} {K} 2 (period 1 1) (both {C 2} {C 2} 2 (period 1 1) (period 1 1)))

    ten : Killed 6 (π'Gr 23 (S₊∙ 14))
    ten = Chart.period 5 _ (TenthComplete.stable 2)

abstract
  connected : isConnected 5 (typ Five.Y)
  connected = isConnectedSubtr 5 10 (isConnectedCofib 13 {f = fst Five.g}
    (isConnectedFunCancel' (fst Five.g) (λ _ → tt) 14
      (isConnected→isConnectedFun 15 (sphereConnected 14))
      (isConnected→isConnectedFun 14 (isConnectedSubtr 14 1 (sphereConnected 14)))))

  twenty-four : isContr (π' 24 Five.Y)
  twenty-four = A.gap 2 6 (inverse 5 2 3 1 refl) (inverse 6 5 5 4 refl) nine ten

  twenty-five : isContr (π' 25 Five.Y)
  twenty-five = B.gap 6 504 (inverse 5 6 1 1 refl) (inverse 504 5 101 1 refl)
    ten (Chart.period 503 _ (U.eleven 1))
