{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWeightBasisAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights as Weights
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarCohomology as Cobar
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Select
import HopfInvariantOne.Comparison.Homology as HC

-- The explicit count-vector basis intertwines weight projection on
-- cochains with selection of count vectors of the same internal weight.
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightProjection as Projection
import HopfInvariantOne.Algebra.CochainHomologyClasses as Classes

module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) (q : ℕ) where
  open Projection.At n ks s q public
  module B = Cobar.At.Cohomology n q using (module V; module Counts; count-basis; atomicCycle; on-basis)
  module H = B.V
  module S = Select.Construction (B.Counts.V.Index r) (λ _ → AC.Scalars)
  keep : B.Counts.V.Index r → Bool
  keep a = s (Weights.dot ks (a .fst))
  module Map = HC.Induced {source = C.complex q} {target = C.complex q} chain
  private
    module Law = Classes.Map (C.complex q) (C.complex q) chain
    proj : AbGroupHom H.Homology H.Homology
    proj = Map.onHomologyHom
    β : AbGroupHom S.Total H.Homology
    β = GroupEquiv→GroupHom B.count-basis
    zeroₕ : H.Homology .fst
    zeroₕ = H.Hg.0g
    conditional : Bool → H.Homology .fst → H.Homology .fst
    conditional false x = zeroₕ
    conditional true x = x
    scalar-cut : ∀ b x → β .fst (S.conditional b .fst x) ≡ conditional b (β .fst x)
    scalar-cut false x = IsGroupHom.pres1 (β .snd)
    scalar-cut true x = refl
    scalar-class : ∀ b (v : H.Cycles .fst) (u : H.Cycles .fst)
      → (∀ as → u .fst as ≡ W.W.gate b (v .fst as)) → H.class u ≡ conditional b (H.class v)
    scalar-class false v u p = cong H.class (H.cycle≡ {x = u} {y = H.Zg.0g} (funExt p)) ∙ IsGroupHom.pres1 (H.classHom .snd)
    scalar-class true v u p = cong H.class (H.cycle≡ {x = u} {y = v} (funExt p))
    true-basis : ∀ a → proj .fst (β .fst (S.basis a .fst true)) ≡ β .fst (S.select keep .fst (S.basis a .fst true))
    true-basis a = cong (proj .fst) (B.on-basis a) ∙ Law.class-law (B.atomicCycle w)
      ∙ scalar-class (keep a) (B.atomicCycle w) (Map.onCycles (B.atomicCycle w)) (λ as →
        W.select-atomic r s w as ∙ cong (λ x → W.W.gate (s (Weights.dot ks x)) (W.atomic r w as)) (rep .snd))
      ∙ cong (conditional (keep a)) (sym (B.on-basis a)) ∙ sym (scalar-cut (keep a) (S.basis a .fst true))
      where
      rep : Σ[ v ∈ B.Counts.W.Word r ] B.Counts.V.count r v ≡ a .fst
      rep = B.Counts.V.representative r a
      w : B.Counts.W.Word r
      w = rep .fst

  commute : ∀ x → Map.onHomology (B.count-basis .fst .fst x) ≡ B.count-basis .fst .fst (S.select keep .fst x)
  commute = S.hom-agreement H.Homology left right generators
    where
    left right : AbGroupHom S.Total H.Homology
    left = compGroupHom β proj
    right = compGroupHom (S.select keep) β
    generators : ∀ a v → left .fst (S.basis a .fst v) ≡ right .fst (S.basis a .fst v)
    generators a false = IsGroupHom.pres1 (compGroupHom (S.basis a) left .snd)
      ∙ sym (IsGroupHom.pres1 (compGroupHom (S.basis a) right .snd))
    generators a true = true-basis a

