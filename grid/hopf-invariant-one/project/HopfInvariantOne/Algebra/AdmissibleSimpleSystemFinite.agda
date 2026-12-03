{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite where

-- The number of binary masks may be large, but the required degreewise
-- enumerations are untruncated finite ordinals; no choice of basis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (isFinOrdUnit; EquivPresIsFinOrd; isFinOrdFin)
open import Cubical.Data.FinSet.Constructors using (isFinOrd×; isFinOrdΠ; isFinOrdΣ)
open import Cubical.Data.SumFin.Properties using (SumFin2≃Bool; FinData≃SumFin)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.AdmissibleSimpleSystem as S
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates

finite-mask : ∀ d → isFinOrd (Bits.Mask d)
finite-mask zero = isFinOrdUnit
finite-mask (suc d) = isFinOrd× Bool (2 , invEquiv SumFin2≃Bool) _ (finite-mask d)

module At (n D : ℕ) (positive : 0 < n) where
  module A = S.At n D positive using (module B; module P; squarefree-basis)
  finite-row : isFinOrd (F.Fin A.B.C.size)
  finite-row = A.B.C.size , FinData≃SumFin
  finite-rows : isFinOrd A.B.Rows
  finite-rows = isFinOrdΠ _ finite-row _ (λ _ → finite-mask D)
  enumeration : isFinOrd A.B.Squarefree
  enumeration = isFinOrdΣ _ finite-rows _ λ r → DecProp→isFinOrd
    (((A.B.weight r ≡ D) , isSetℕ _ _) , discreteℕ (A.B.weight r) D)
  rank = enumeration .fst
  module C = Coordinates.Enumerated A.B.Squarefree (CommRing→AbGroup BoolCR)
    rank (compEquiv (enumeration .snd) (invEquiv FinData≃SumFin))
  coordinates : AbGroupEquiv (A.P.Homogeneous D) C.Coordinates
  coordinates = compGroupEquiv (invGroupEquiv A.squarefree-basis) C.equivalence
