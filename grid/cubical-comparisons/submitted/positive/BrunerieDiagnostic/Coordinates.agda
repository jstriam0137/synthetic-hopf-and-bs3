{-# OPTIONS --safe --cubical #-}
module BrunerieDiagnostic.Coordinates where

-- Coordinates of ONE specified group element in different integral bases.
-- This theorem does not identify different Whitehead-square elements and
-- does not construct the integral coordinate equivalence from a fibration.
-- It isolates precisely why a signed map-level comparison is unnecessary
-- when the desired conclusion is only the absolute Brunerie number.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int using (ℤ; abs)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (absGroupEquivℤGroup)

module IntegralCoordinates (G : Group₀) where

  coordinate : GroupEquiv ℤGroup G → fst G → ℤ
  coordinate basis x = invEq (fst basis) x

  absolute-coordinate : GroupEquiv ℤGroup G → fst G → ℕ
  absolute-coordinate basis x = abs (coordinate basis x)

  basis-independence : (basis₁ basis₂ : GroupEquiv ℤGroup G) (x : fst G)
    → absolute-coordinate basis₁ x ≡ absolute-coordinate basis₂ x
  basis-independence = absGroupEquivℤGroup

  transfer-absolute-value : (reference chosen : GroupEquiv ℤGroup G)
    (x : fst G) (n : ℕ)
    → absolute-coordinate reference x ≡ n
    → absolute-coordinate chosen x ≡ n
  transfer-absolute-value reference chosen x n value =
    sym (basis-independence reference chosen x) ∙ value

  transfer-Brunerie-two : (reference chosen : GroupEquiv ℤGroup G)
    (whitehead-square : fst G)
    → absolute-coordinate reference whitehead-square ≡ 2
    → absolute-coordinate chosen whitehead-square ≡ 2
  transfer-Brunerie-two reference chosen whitehead-square =
    transfer-absolute-value reference chosen whitehead-square 2

