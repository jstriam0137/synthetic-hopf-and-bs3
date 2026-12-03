{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteBinaryBasisCardinality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat.Base using (_^_)
open import Cubical.Data.FinSet.Base using (FinSet; isFinSet; card)
open import Cubical.Data.FinSet.Properties using (isFinSetBool; isFinSet→Discrete; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSet→)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv; card→)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coords
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Select

module At (I : FinSet ℓ-zero) (H : AbGroup ℓ-zero) where
  module U = Select.Construction (I .fst) (λ _ → AC.Scalars)
  private module Co = Coords.Canonical (I .fst) (isFinSet→Discrete (I .snd)) AC.Scalars
  module Basis (basis : AbGroupEquiv U.Total H) where
    bools : FinSet ℓ-zero
    bools = Bool , isFinSetBool
    coordinates : H .fst ≃ (I .fst → Bool)
    coordinates = compEquiv (invEquiv (basis .fst)) (Co.equivalence (I .snd) .fst)
    finite : isFinSet (H .fst)
    finite = EquivPresIsFinSet (invEquiv coordinates) (isFinSet→ I bools)
    cardinality : card (_ , finite) ≡ 2 ^ card I
    cardinality = cardEquiv (_ , finite) (_ , isFinSet→ I bools) PT.∣ coordinates ∣₁ ∙ card→ I bools
