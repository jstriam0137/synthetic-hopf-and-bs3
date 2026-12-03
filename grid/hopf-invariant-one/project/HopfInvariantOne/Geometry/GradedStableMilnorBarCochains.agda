{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedStableMilnorBarCochains where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as Mixed
import HopfInvariantOne.Algebra.MilnorPositiveGradedRows as Graded
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Algebra.FinitePositiveDegreeProfiles as Profiles
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Algebra.GroupedScalarCoordinates as Fiber
import HopfInvariantOne.Algebra.FiniteCoordinateRelabeling as Relabel
import HopfInvariantOne.Algebra.FiniteCoordinateDuality as Dual
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Direct
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A

Cutoffs = (e : ℕ) → Σ[ k ∈ ℕ ] suc e < suc k
canonical : Cutoffs
canonical e = suc e , ≤-refl

module In (range : Cutoffs) where
  slot : ℕ → A.Slot
  slot e .A.Slot.k = range e .fst
  slot e .A.Slot.d = e
  slot e .A.Slot.window = range e .snd
  slots : (n : ℕ) → (F.Fin n → ℕ) → L.List A.Slot
  slots zero e = L.[]
  slots (suc n) e = slot (e F.zero) L.∷ slots n (λ i → e (F.suc i))
  tuple : ∀ n e → Mixed.At.Rows n e → A.Indices (slots n e)
  tuple zero e r = tt
  tuple (suc n) e r = r F.zero , tuple n (λ i → e (F.suc i)) (λ i → r (F.suc i))
  untuple : ∀ n e → A.Indices (slots n e) → Mixed.At.Rows n e
  untuple zero e x ()
  untuple (suc n) e (x , xs) F.zero = x
  untuple (suc n) e (x , xs) (F.suc j) = untuple n (λ i → e (F.suc i)) xs j
  private
    tuple-sec : ∀ n e z → tuple n e (untuple n e z) ≡ z
    tuple-sec zero e tt = refl
    tuple-sec (suc n) e (x , xs) = cong (x ,_) (tuple-sec n (λ i → e (F.suc i)) xs)
    tuple-ret : ∀ n e r → untuple n e (tuple n e r) ≡ r
    tuple-ret zero e r = funExt λ ()
    tuple-ret (suc n) e r = funExt λ { F.zero → refl ; (F.suc j) → funExt⁻ (tuple-ret n (λ i → e (F.suc i)) (λ i → r (F.suc i))) j }

  module At (n d : ℕ) where
    module P = Partition.At n d using (Profile; module M; Index; indices; module Grouped)
    lists : P.Profile → L.List A.Slot
    lists q = slots n (q .fst)
    module Sum = DS.Construction P.Profile (λ q → A.Bar (lists q))
    Bar = Sum.Total
    private
      module Row (q : P.Profile) where
        ss = lists q
        module C = Direct.Canonical (A.Indices ss) (isFinSet→Discrete (A.finite ss)) Scalars
        labels = isoToEquiv (iso (tuple n (q .fst)) (untuple n (q .fst)) (tuple-sec n (q .fst)) (tuple-ret n (q .fst)))
        finite = EquivPresIsFinSet (invEquiv labels) (A.finite ss)
        module Change = Reindex.Reindex (P.M.Rows q) (A.Indices ss) labels Scalars
        chart : AbGroupEquiv (A.Bar ss) (P.Grouped.Fiber.Total q)
        chart = compGroupEquiv (A.coordinates ss) (invGroupEquiv (compGroupEquiv Change.equivalence (C.equivalence (A.finite ss))))
      module Bundle = Reindex.Components P.Profile (λ q → A.Bar (lists q)) P.Grouped.Fiber.Total Row.chart
      flat = compGroupEquiv Bundle.equivalence (invGroupEquiv P.Grouped.equivalence)
      finite : isFinSet P.Index
      finite = isFinSetΣ (P.Profile , Profiles.At.finite n d) (λ q → P.M.Rows q , Row.finite q)
      module C = Direct.Canonical P.Index (isFinSet→Discrete finite) Scalars
      observation = compGroupEquiv flat (C.equivalence finite)
      module D = Dual.At.From P.Index finite Bar observation
      module G = Graded.At n d using (module Free; Rows; basis)
      module R = Reindex.Reindex G.Rows P.Index (isoToEquiv P.indices) Scalars
    -- The complete homogeneous cobar cochain group, including every positive
    -- composition of the internal degree, is dual to the genuine graded bar term.
    comparison : AbGroupEquiv (BG.N d n) (HomAbGroup Bar Scalars)
    comparison = compGroupEquiv (invGroupEquiv G.basis) (compGroupEquiv R.equivalence D.equivalence)
    computes : ∀ r x → comparison .fst .fst (G.basis .fst .fst (G.Free.basis r .fst true)) .fst x ≡ observation .fst .fst x (Iso.fun P.indices r)
    computes r x = cong (λ z → D.equivalence .fst .fst (R.forward .fst z) .fst x) (retEq (G.basis .fst) (G.Free.basis r .fst true))
      ∙ cong (λ h → h .fst x) (D.on-generator (Iso.fun P.indices r))

    module Read (r : G.Rows) where
      label = Iso.fun P.indices r
      q = label .fst
      position = label .snd
      monomial = G.basis .fst .fst (G.Free.basis r .fst true)
      private
        module Reads = Fiber.At P.Profile P.M.Rows (Profiles.At.finite n d) Row.finite
        module Cq = Row q
        module Coordinate = Relabel.At (P.M.Rows q) (A.Indices (lists q)) Cq.labels (Cq.finite) (A.finite (lists q))
        restored : ∀ x → Cq.C.forward .fst (Cq.Change.forward .fst (Cq.chart .fst .fst x)) ≡ A.coordinates (lists q) .fst .fst x
        restored x = secEq (compGroupEquiv Cq.Change.equivalence (Cq.C.equivalence (A.finite (lists q))) .fst) (A.coordinates (lists q) .fst .fst x)
      on-profile : ∀ x → comparison .fst .fst monomial .fst (Sum.basis q .fst x)
        ≡ A.coordinates (lists q) .fst .fst x (tuple n (q .fst) position)
      on-profile x = computes r (Sum.basis q .fst x) ∙ Reads.same q position (Cq.chart .fst .fst x)
        ∙ Coordinate.coordinate position (Cq.chart .fst .fst x) ∙ funExt⁻ (restored x) (tuple n (q .fst) position)
      off-profile : ∀ (p : P.Profile) → ¬ (p ≡ q) → ∀ x → comparison .fst .fst monomial .fst (Sum.basis p .fst x) ≡ false
      off-profile p ne x = computes r (Sum.basis p .fst x) ∙ Reads.off p q ne position (Row.chart p .fst .fst x)
