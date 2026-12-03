{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleMaximalRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite using (finite-mask)
open import HopfInvariantOne.Serre.FiniteCoefficientTensor using (cohomology-double-zero)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
import HopfInvariantOne.Algebra.MaximalMaskProbes as Criterion
import HopfInvariantOne.Serre.AdmissibleFiberMaskCount as Count
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart
import HopfInvariantOne.Geometry.EMAdmissibleMaskIndependence as Mask

module At (k D t : ℕ) (le : t ≤ D) where
  private module P = Chart.At k D using (l; wt; value; module B; module C)
  Index = P.C.Slice t
  H = coHomGr t ℤ/2 P.B.X
  private
    module M = Mask.At.In.G k D t le using (synthesis; on-generator; independent)
    reflects : (a b : Index) → a .fst ≡ b .fst → a ≡ b
    reflects a b = Σ≡Prop (λ _ → isSetℕ _ _)
    module G = Criterion.At P.l Index (Count.At.labels k D t le) fst reflects H (P.value t)
      using (Probes; length; module From)
  open G public using (Probes; length)
  module From (p : Probes) where
    abstract
      independent : M.independent
      independent = G.From.independent p M.synthesis M.on-generator
