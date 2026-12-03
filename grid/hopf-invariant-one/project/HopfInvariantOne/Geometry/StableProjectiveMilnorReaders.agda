{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableProjectiveMilnorReaders where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; <-weaken)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Fin
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exponents
import HopfInvariantOne.Algebra.FiniteTriangularRawReads as Raw
import HopfInvariantOne.Algebra.ProjectiveMilnorMultiplicity as Multiplicity
import HopfInvariantOne.Algebra.ProjectiveLeadingAdmissiblePlan as Plan
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Leading
import HopfInvariantOne.Geometry.MilnorTensorWordEntries as Test
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable

module InWindow (k d : ℕ) (small : d < suc k) where
  n = suc k
  t = n + d
  module M = Test.At k using (Label; key; raw; entry; diagonal; above; module T)
  module B = Stable.InWindow k d small using (equivalence; on-word)
  H = coHomGr t ℤ/2 M.T.U.Space
  module Milnor = Exponents.InDegree d using (Exponents; iso)
  label : BasisWord d → M.Label
  label (w , ad , e) = w , ad , ≤-trans (W.excess≤degree w) (subst (λ s → s Cubical.Data.Nat.Order.≤ n) (sym e) (<-weaken small))
  private
    inject : ∀ a b → M.key (label a) ≡ M.key (label b) → a ≡ b
    inject a b e = Σ≡Prop (λ w → isProp× (W.admissible-prop w) (isSetℕ _ _)) (cong fst (Leading.At.injective k (label a) (label b) e))
    module A = Raw.At (BasisWord d) (Fin.InDegree.enumeration d) (λ i → M.key (label i)) inject using (module From)
    module F = A.From H B.equivalence (λ i → M.raw (label i) t) using (module Given; forward; axis)
    compares : ∀ i j → M.raw (label i) t .fst (F.axis j) ≡ M.entry (label i) (label j)
    compares i j = cong (R.read M.T.U.Space (M.raw (label i))) (B.on-word j)
    verifies = F.Given.verifies (λ i → compares i i ∙ M.diagonal (label i))
      (λ i j e → compares i j ∙ M.above (label i) (label j) e)
    reorder : AbGroupEquiv (ΠAbGroup {X = BasisWord d} (λ _ → Scalars)) (ΠAbGroup {X = Milnor.Exponents} (λ _ → Scalars))
    reorder .fst = isoToEquiv (iso (λ f u → f (Iso.fun Milnor.iso u)) (λ g w → g (Iso.inv Milnor.iso w))
      (λ g → funExt λ u → cong g (Iso.ret Milnor.iso u)) (λ f → funExt λ w → cong f (Iso.sec Milnor.iso w)))
    reorder .snd = makeIsGroupHom λ _ _ → refl
  word-chart : AbGroupEquiv H (ΠAbGroup {X = BasisWord d} (λ _ → Scalars))
  word-chart = (F.forward .fst , verifies) , F.forward .snd
  chart : AbGroupEquiv H (ΠAbGroup {X = Milnor.Exponents} (λ _ → Scalars))
  chart = compGroupEquiv word-chart reorder
  coordinate : (x : H .fst) (u : Milnor.Exponents) →
    chart .fst .fst x u ≡ M.raw (label (Iso.fun Milnor.iso u)) t .fst x
  coordinate x u = refl
  multiplicity : (u : Milnor.Exponents) (j : ℕ) →
    Multiplicity.copies j (M.key (label (Iso.fun Milnor.iso u))) ≡ Multiplicity.digit j (u .fst)
  multiplicity u j = Multiplicity.histogram (Plan.admissible n (v .fst) (v .snd .fst) (v .snd .snd) .snd .fst) j
    ∙ cong (Multiplicity.digit j) (cong fst (Iso.ret Milnor.iso u))
    where v = label (Iso.fun Milnor.iso u)
