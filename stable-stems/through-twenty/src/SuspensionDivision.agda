{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspensionDivision where

-- Assemble any run of double-suspension comparisons. The indexing
-- keeps commutativity available at an arbitrary number of steps.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (Reduced; module Along)
open import PrimaryVanishing using (Free)
import PrimaryVanishing
import DoubleUnit

module At (p n d : ℕ) where
  S = λ (r : ℕ) → S₊∙ (suc (r · 2 + d))
  G = λ (r : ℕ) → π'Gr (suc (r · 2 + n)) (S r)
  comm = λ (r : ℕ) → π'-comm (r · 2 + n) {A = S r}
  E² = λ (r : ℕ) → DoubleUnit.On.At.E (S r) (suc (r · 2 + n))

  E : (r : ℕ) → GroupHom (G 0) (G r)
  E zero = idGroupHom
  E (suc r) = compGroupHom (E r) (E² r)
  Test : ℕ → Type₀
  Test r = Divides p (E r)

  abstract
    step : (r : ℕ) → Test r → Divides p (E² r) → Test (suc r)
    step r = By.compose p (E r) (E² r)

    free : (r : ℕ) → Test r → Free p (G 0) → Free p (G r)
    free r = PrimaryVanishing.At.along p (E r)

  module AtStep (r : ℕ) (u : Test r) (h : Reduced p (G 0)) where
    module A = Along p (comm 0) (comm r) (E r) u h
    open A public using (equivalence; target; reduce)
