{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveDoubleNext where

-- The same length-five comparison one dimension higher.
-- This time the two relevant homotopy groups of the target vanish.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import MultipleLift using (Divides)
open import RelativeMultiple using (Divisible)
open import FiveResidual using (j; Y)
open import LengthFive using (module F)
open import LengthFiveClear using (Period)
open import FiveDoubleCore using (module U; gap; high)
import FiveResidualNext as Row
import FiveHopfCone as Cone
import ExceptionalDivision

module D = ExceptionalDivision.At j 5 15 Y using (module Detect; module M; C)
private
  clear : isContr (fst D.C)
  clear = gap 17 Cone.next

  module At (w : Row.Comparison) where
    module V = D.Detect (F.S.connected refl) high (gap 18 Cone.high)
      (λ _ → isContr→isProp clear _ _) (fst w) (snd w)

    transfer : Divides 5 (U.At.E 18)
    transfer = U.At.transfer 18 5 (V.gap clear)

abstract
  division : Period → Divides 5 (U.At.E 18)
  division h x y p = T.rec T.squash₁ (λ w → At.transfer w x y p)
    (Row.exists h Cone.all Cone.all-next)

  divide : Period → Divisible 5 D.M.D
  divide h x = T.rec T.squash₁ (λ w → At.V.divide w x)
    (Row.exists h Cone.all Cone.all-next)
