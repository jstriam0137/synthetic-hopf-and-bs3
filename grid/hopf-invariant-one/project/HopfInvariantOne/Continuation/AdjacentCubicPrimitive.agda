{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentCubicPrimitive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumRight; zero-≤; suc-≤-suc)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangCobarFilteredCycles as Layer
import HopfInvariantOne.Algebra.MayDegreeFiltrationBound as Bound
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Continuation.CubicMayLeading as Cubic
import HopfInvariantOne.Continuation.AdjacentMayPairSupport as Support
import HopfInvariantOne.Continuation.FilteredLeadingReduction as Red

private
  strip : (n : ℕ) {u v : ℕ} → n + u ≡ n + v → u ≡ v
  strip zero e = e
  strip (suc n) e = strip n (N.injSuc e)

  three-below : (n : ℕ) → 3 ≤ 3 + n
  three-below n = suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))

module Descent (d j : ℕ) (deg : d ≡ 3 · CF.twoPower j)
  (z : Layer.InDegree.K.Cycles d 3 .fst)
  (nonzero : Layer.InDegree.leading d 3 .fst z ≡ Layer.InDegree.A.Cohomology.Hg.0g d 3 2 → ⊥) where
  private
    module F = Layer.InDegree.F d
    module A = Layer.InDegree.A d
    module H = A.Cohomology 3 2
  Primitive : ℕ → Type₀
  Primitive w = Σ[ a ∈ F.Filtered w 2 .fst ] BG.d d 2 .fst (a .fst) ≡ z .fst .fst

  module Step (p : ℕ) (le : 3 ≤ p) (b : Primitive (suc p)) where
    private
      module D = Red.At.On d p 1 (b .fst) (F.enlarge 3 p le 3 .fst (z .fst)) (b .snd)
    reduce : (suc p ≡ 2 → ⊥) → (suc p ≡ 6 → ⊥) → PT.∥ Primitive p ∥₁
    reduce low high = PT.map (λ r → r .fst , D.boundary-preserved r)
      (D.lower (isContr→isProp (Support.At.off-weights d j deg p low high) _ _))

  no-three : Primitive 3 → ⊥
  no-three (b , db) = nonzero (H.image→class-zero (Layer.InDegree.gradedCycle d 3 .fst z)
    PT.∣ A.Quotient.class 3 2 b , H.cycle≡ (A.d-on-class 3 2 b
      ∙ cong (A.Quotient.class 3 3) (kerGroup≡ (F.discard 3 3) db)) ∣₁)

  no-four : Primitive 4 → ⊥
  no-four b = PT.rec Empty.isProp⊥ no-three (Step.reduce 3 (three-below 0) b
    (λ h → N.snotz (strip 2 h)) (λ h → N.znots (strip 4 h)))

  no-five : Primitive 5 → ⊥
  no-five b = PT.rec Empty.isProp⊥ no-four (Step.reduce 4 (three-below 1) b
    (λ h → N.snotz (strip 2 h)) (λ h → N.znots (strip 5 h)))

  descend : (t : ℕ) → Primitive (6 + t) → PT.∥ Primitive 6 ∥₁
  descend zero b = PT.∣ b ∣₁
  descend (suc t) b = PT.rec PT.squash₁ (descend t)
    (Step.reduce (6 + t) (three-below (3 + t)) b
      (λ h → N.snotz (strip 2 h)) (λ h → N.snotz (strip 6 h)))

  from-unbounded : (a : BG.N d 2 .fst) → BG.d d 2 .fst a ≡ z .fst .fst → PT.∥ Primitive 6 ∥₁
  from-unbounded a h = descend d (Bound.InDegree.entire d (6 + d) ≤SumRight 2 .fst a , h)

module At (m : ℕ) where
  private module Z = Cubic.At m
  module D = Descent Z.d Z.j refl Z.z Z.leading-nonzero
  weight-six = D.from-unbounded Z.filling Z.boundary
  no-five = D.no-five
