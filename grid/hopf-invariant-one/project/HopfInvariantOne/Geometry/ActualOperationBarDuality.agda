{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualOperationBarDuality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv; compGroupEquiv; compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FinitePositiveDegreeProfiles as Profiles
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Algebra.DependentDirectSumGrouping as Grouping
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Finite
import HopfInvariantOne.Algebra.DirectSumEquivalences as Change
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global
import HopfInvariantOne.Geometry.GenuineOperationBarComparison as Compare
import HopfInvariantOne.Geometry.ActualOperationBarChains as Chain

module Points (range : Global.Cutoffs) (n d : ℕ) where
  module B = Global.In.At range n d using (Bar; lists)
  module P = Partition.At n d using (Profile)
  private
    module S = Grouping.At P.Profile (λ p → A.Indices (B.lists p)) (λ _ _ → Scalars)
    module Fiber (p : P.Profile) where
      ss = B.lists p
      module D = Finite.Canonical (A.Indices ss) (isFinSet→Discrete (A.finite ss)) Scalars
      chart = compGroupEquiv (A.coordinates ss) (invGroupEquiv (D.equivalence (A.finite ss)))
    module R = Change.Components P.Profile (λ p → A.Bar (B.lists p)) S.Fiber.Total Fiber.chart
    Index = Σ P.Profile (λ p → A.Indices (B.lists p))
    finite : isFinSet Index
    finite = isFinSetΣ (P.Profile , Profiles.At.finite n d) (λ p → A.Indices (B.lists p) , A.finite (B.lists p))
    module Flat = Finite.Canonical Index (isFinSet→Discrete finite) Scalars
    chart : AbGroupEquiv B.Bar (ΠAbGroup {X = Index} (λ _ → Scalars))
    chart = compGroupEquiv R.equivalence (compGroupEquiv (invGroupEquiv S.equivalence) (Flat.equivalence finite))
    at : Index → AbGroupHom B.Bar Scalars
    at i .fst x = chart .fst .fst x i
    at i .snd = makeIsGroupHom (λ x y → funExt⁻ (IsGroupHom.pres· (chart .snd) x y) i)
  separates : ∀ x y → ((f : AbGroupHom B.Bar Scalars) → f .fst x ≡ f .fst y) → x ≡ y
  separates x y h = sym (retEq (chart .fst) x) ∙ cong (invEq (chart .fst)) (funExt λ i → h (at i)) ∙ retEq (chart .fst) y

module At (range : Global.Cutoffs) (n d : ℕ) where
  module B = Chain.At range n d
  module C = Chain.At range (suc n) d
  module M = Compare.In.InArity range d n
  private module Z = H.ShortComplex M.complex
  square-zero : ∀ z → B.boundary .fst (C.boundary .fst z) ≡ AbGroupStr.0g (B.Target.Bar .snd)
  square-zero z = Points.separates range n d _ _ λ f → sym (cong (λ h → h .fst (C.boundary .fst z)) (B.adjoint f))
    ∙ sym (cong (λ h → h .fst z) (C.adjoint (B.B.differential .fst f)))
    ∙ cong (λ h → h .fst z) (Z.square-zero f) ∙ sym (IsGroupHom.pres1 (f .snd))
  complex : H.ShortComplex ℓ-zero
  complex .H.ShortComplex.Incoming = C.Source.Bar
  complex .H.ShortComplex.Middle = B.Source.Bar
  complex .H.ShortComplex.Outgoing = B.Target.Bar
  complex .H.ShortComplex.incoming = C.boundary
  complex .H.ShortComplex.outgoing = B.boundary
  complex .H.ShortComplex.square-zero = square-zero
  dual-chain : ∀ x → Global.In.At.comparison range (suc n) d .fst .fst (BG.d d n .fst x)
    ≡ compGroupHom B.boundary (Global.In.At.comparison range n d .fst .fst x)
  dual-chain x = Compare.In.Step.commutes range d n x ∙ B.adjoint _
