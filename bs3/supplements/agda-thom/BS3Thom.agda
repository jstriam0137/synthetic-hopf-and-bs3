{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BS3Thom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.HITs.Sn.Base
import SyntheticGeometry.BS3.Closed as Closed
import SphereMapThom as Thom

private
  module Q = Closed.Quaternionic
  module O = Closed.Octonion
  -- The pointing supplies an actual point in the principal fibre of HP¹.
  q-fibre = Q.hopf-fibre (ptSn 4)
  q-chart : fiber Q.hopf (ptSn 4) ≃ S₊ 3
  q-chart = compEquiv q-fibre
    (Q.trivialize 1 (invEq Q.line (ptSn 4))
      (q-fibre .fst (ptSn 7 , Q.hopf-pointed .snd)) .fst)

module Quaternionic = Thom.ForMap 2 6 (λ p → znots (cong (_∸ 3) p))
  Q.hopf (ptSn 4) q-chart

module Octonionic = Thom.ForMap 6 14 (λ p → znots (cong (_∸ 7) p))
  (O.projection .fst) (ptSn 8) (O.base-fiber .fst)
