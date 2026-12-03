{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayFrobeniusFiltration where

-- Every iterated Frobenius preserves every May filtration subgroup
-- of the actual polynomial ring. It acts on a monomial by multiplying
-- all exponents by a power of two, which preserves their popcounts.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayFilteredMap as BinaryMap
import HopfInvariantOne.Algebra.PolynomialFilteredMap as Map

module Construction (arity : ℕ) where
  module F = Filtration.Construction arity
  module E = BinaryMap.Evaluation arity
  module Powers = CF.CharacteristicTwo F.Ring (CP.two-zero F.W.Variable)
  open F.W.M using (Monomial; power)

  monomial-bound : (k p : ℕ) (m : Monomial) → F.within p m ≡ true
    → F.Level.discard p .fst (Powers.frobenius k (F.P.monomial-value m)) ≡ F.R.0r
  monomial-bound k p m chosen = cong (F.Level.discard p .fst) (sym (E.monomial-frobenius m k))
    ∙ F.monomial p (power m (CF.twoPower k))
        (subst (_≤ p) (sym (F.W.weight-power-two m k)) (F.within-sound p m chosen)) .snd

  module At (k p : ℕ) = Map.Construction F.W.Variable F.W.Variable
    (F.within p) (F.within p) (CP.additiveHom (Powers.frobeniusHom k))
  module Restricted (k p : ℕ) = At.Restriction k p (monomial-bound k p)

  frobenius : (k p : ℕ) → AbGroupHom (F.Filtered p) (F.Filtered p)
  frobenius k p = Restricted.restrict k p

  underlying : (k p : ℕ) (x : F.Filtered p .fst)
    → frobenius k p .fst x .fst ≡ Powers.frobenius k (x .fst)
  underlying k p x = refl
