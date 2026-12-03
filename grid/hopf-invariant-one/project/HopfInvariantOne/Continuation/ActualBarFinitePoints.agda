{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ActualBarFinitePoints where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinSet using (isFinSet; isFinSetBool; isFinSet→Discrete; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet→)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv; compGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FinitePositiveDegreeProfiles as Profiles
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Algebra.DependentDirectSumGrouping as Grouping
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Finite
import HopfInvariantOne.Algebra.DirectSumEquivalences as Change
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global

-- The chart is the finite profile chart used in ActualOperationBarDuality.Points.
-- Its explicit coordinate set supplies finite search for a dual bar cycle.
module At (range : Global.Cutoffs) (n d : ℕ) where
  private
    module B = Global.In.At range n d using (Bar; lists)
    module P = Partition.At n d using (Profile)
    module S = Grouping.At P.Profile (λ p → A.Indices (B.lists p)) (λ _ _ → Scalars)
    module Fiber (p : P.Profile) where
      ss = B.lists p
      module D = Finite.Canonical (A.Indices ss) (isFinSet→Discrete (A.finite ss)) Scalars
      local = compGroupEquiv (A.coordinates ss) (invGroupEquiv (D.equivalence (A.finite ss)))
    module R = Change.Components P.Profile (λ p → A.Bar (B.lists p)) S.Fiber.Total Fiber.local

  Index = Σ P.Profile (λ p → A.Indices (B.lists p))
  finite : isFinSet Index
  finite = isFinSetΣ (P.Profile , Profiles.At.finite n d) (λ p → A.Indices (B.lists p) , A.finite (B.lists p))
  private module Flat = Finite.Canonical Index (isFinSet→Discrete finite) Scalars
  chart : AbGroupEquiv B.Bar (ΠAbGroup {X = Index} (λ _ → Scalars))
  chart = compGroupEquiv R.equivalence (compGroupEquiv (invGroupEquiv S.equivalence) (Flat.equivalence finite))
  finite-bar : isFinSet (B.Bar .fst)
  finite-bar = EquivPresIsFinSet (invEquiv (chart .fst)) (isFinSet→ (Index , finite) (Bool , isFinSetBool))
  at : Index → AbGroupHom B.Bar Scalars
  at i .fst x = chart .fst .fst x i
  at i .snd = makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (chart .snd) x y) i
