{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeSlotFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; discreteℕ; isSetℕ)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinSet; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ; isFinOrdΠ)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite using (finite-mask)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.SquarefreeSlotIndices as Slots
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Direct

module At {l : ℕ} (ks : V.Vec ℕ l) (s t : ℕ) where
  module S = Slots.At.In l ks t
  private
    vectors : isFinOrd (V.Vec (Mask l) s)
    vectors = EquivPresIsFinOrd (VP.FinVec≃Vec s) (isFinOrdΠ _ (s , FinData≃SumFin) _ λ _ → finite-mask l)
    rows : isFinOrd (S.R.Row s t)
    rows = isFinOrdΣ _ vectors _ λ ms → DecProp→isFinOrd (((S.R.total ms ≡ t) , isSetℕ _ _) , discreteℕ (S.R.total ms) t)
  finite : isFinSet (S.W.Index s)
  finite = isFinOrd→isFinSet (EquivPresIsFinOrd (isoToEquiv (invIso (S.index s))) rows)
  module C = Direct.Canonical (S.W.Index s) (isFinSet→Discrete finite) Scalars using (module S; basis-diagonal; basis-off-diagonal; equivalence)
  coordinates = C.equivalence finite
