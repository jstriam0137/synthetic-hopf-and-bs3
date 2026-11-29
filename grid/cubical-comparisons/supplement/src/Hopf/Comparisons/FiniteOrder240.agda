{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Comparisons.FiniteOrder240 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.Whitehead using ([_∣_])
import HopfStable.WhiteheadSuspension as Whitehead
import HopfStable.StableTowers as Towers
import Hopf.Comparisons.FiniteTupleExports as Finite
import Hopf.Comparisons.OrderCorrection as A

G = π'Gr 14 (S₊∙ 8)
H = π'Gr 15 (S₊∙ 9)
suspension = suspMapπ'Hom {A = S₊∙ 8} 14
square = ∣ [_∣_] {X = S₊∙ 8} {n = 7} {m = 7} (idfun∙ (S₊∙ 8)) (idfun∙ (S₊∙ 8)) ∣₂
squareVanishes = Whitehead.Product.whitehead-product-in-suspension-kernel 6 6 (S₊∙ 8)
  (idfun∙ (S₊∙ 8)) (idfun∙ (S₊∙ 8))

correction = A.Correction.correction G H suspension square squareVanishes Finite.Octonions.class
Order240Inputs = A.Correction.Even.Inputs G H suspension square squareVanishes Finite.Octonions.class 59
suspendedOrder = A.Correction.Even.orderOfImage G H suspension square squareVanishes Finite.Octonions.class 59
stableOrder = λ (inputs : Order240Inputs) →
  Towers.Octonionic.Class.order-persists Finite.Octonions.suspended 240 (suspendedOrder inputs)
