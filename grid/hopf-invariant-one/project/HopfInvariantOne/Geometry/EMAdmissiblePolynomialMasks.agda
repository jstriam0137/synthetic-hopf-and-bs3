{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePolynomialMasks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Geometry.EMAdmissibleMaskPolynomialValue as Value
import HopfInvariantOne.Geometry.EMAdmissibleLetterPolynomial as Letter
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart
import HopfInvariantOne.Serre.AdmissibleSliceMonomial as Window
import HopfInvariantOne.Serre.AdmissibleSliceMonomialValue as Name
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag

module At (k D : ℕ) where
  module P = Chart.At k D using (value; module B; module C)
  module Vd = Window.At k D using (Slice; module In)
  open Letter.At (suc k) public using (eval; variable-value)
  abstract
    polynomial : ∀ t (le : t ≤ D) (i : Vd.Slice t) →
      Path (Tag.Tag.Class P.B.X) (t , P.value t i) (eval (Vd.In.monomials t le .fst i .fst))
    polynomial t le i = Value.At.received k D t i ∙ cong eval (Name.At.name k D t le i)
