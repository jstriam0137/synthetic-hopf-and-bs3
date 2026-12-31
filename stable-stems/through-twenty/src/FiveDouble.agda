{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveDouble where

-- The exceptional double suspension in stem 15. The order-five
-- class on S³ dies in stem 14, detecting the unique possible defect
-- in the next degree.
import Cubical.HITs.PropositionalTruncation as T
open import MultipleLift using (Divides)
open import OddGraph15 using (E²)
import FourteenThirdComplete
import FourteenFifthComplete
import FiveHopfCone as Cone
import FiveResidual
import FiveDoubleCore as Core

abstract
  division : Divides 5 (E² 0)
  division x y p = T.rec2 T.squash₁ (λ e w →
    let module D = Core.Via Cone.chart Cone.next e
    in D.At.transfer w (FourteenFifthComplete.double-three D.a) x y p)
    FourteenThirdComplete.seventeen-three (FiveResidual.exists Cone.all)
