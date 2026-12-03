{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentExtVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (zero-≤; suc-≤-suc)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Continuation.CubicMayLeading as Cubic
import HopfInvariantOne.Continuation.CubicMayCancellation as Cancel
import HopfInvariantOne.Continuation.AdjacentCubicPrimitive as Primitive
import HopfInvariantOne.Continuation.AdjacentMayScalars as Scalars
import HopfInvariantOne.Continuation.AdjacentMayLowerWitness as Low
import HopfInvariantOne.Continuation.FilteredCycleDescent as Filtered
import HopfInvariantOne.Continuation.AdjacentMayCycleInduction as Induct

private
  same-or-zero : {X : Type₀} {o u a b : X} → (a ≡ o) ⊎ (a ≡ u) → (b ≡ o) ⊎ (b ≡ u) →
    (b ≡ o → ⊥) → (a ≡ o) ⊎ (a ≡ b)
  same-or-zero (inl l) _ _ = inl l
  same-or-zero (inr _) (inl r) nz = Empty.rec (nz r)
  same-or-zero (inr l) (inr r) _ = inr (l ∙ sym r)

  change-generator : {X : Type₀} {a o u v : X} → u ≡ v → (a ≡ o) ⊎ (a ≡ u) → (a ≡ o) ⊎ (a ≡ v)
  change-generator eq (inl l) = inl l
  change-generator eq (inr r) = inr (r ∙ eq)

-- The full normalized homogeneous cobar cohomology group in Adams
-- filtration two and internal degree 3 · 2^(m+1) is contractible.
module At (m : ℕ) where
  private
    module S = Scalars.At m
    module Z = Cubic.At m
    module Cert = Primitive.At m
    module C = Filtered.At S.d 1
    module L = Low.At m
    module Six = Cancel.At S.d
    module E₂ = C.A.Cohomology 2 1
    module E₆ = C.A.Cohomology 6 1

    z₅ = C.F.enlarge 3 5 (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))) 3 .fst (Z.z .fst)
    split-six : Six.RankOne
    split-six a b = same-or-zero (S.WeightSix.alternatives a) (S.WeightSix.alternatives b)
    module U = Six.For z₅ Cert.no-five split-six
    six : (x : C.K.Cycles 6 .fst) → C.leading 6 .fst x ≡ E₆.Hg.0g
    six x = C.Step.same-leading 5 x ∙ U.On.zero (x .fst) (cong fst (x .snd)) Cert.weight-six
    u : C.K.Cycles 2 .fst
    u = L.lift , kerGroup≡ (C.F.discard 2 3) L.closed
    exact : C.actual 2 .fst u ≡ C.H.Hg.0g
    exact = cong C.H.class (C.H.cycle≡ refl) ∙ L.class-zero
    leads : L.leading ≡ C.leading 2 .fst u
    leads = cong E₂.class (E₂.cycle≡ refl)
    two : (x : C.A.FirstPagePositive 2 1 .fst) → (x ≡ E₂.Hg.0g) ⊎ (x ≡ C.leading 2 .fst u)
    two x = change-generator leads (S.WeightTwo.alternatives x)
    module D = Induct.At.From S.d S.j refl u exact two six
  vanishes : isContr (BG.CohomologyPositive S.d 1 .fst)
  vanishes = D.vanishing
