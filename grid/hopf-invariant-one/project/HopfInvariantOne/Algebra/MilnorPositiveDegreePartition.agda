{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorPositiveDegreePartition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; predℕ; suc-predℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; zero-<suc; ¬-<-zero)
open import Cubical.Data.Sigma using (Σ≡Prop; Σ-syntax)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exp
import HopfInvariantOne.Algebra.MilnorPositiveGradedRows as Graded
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as Mixed
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MayTensorWeight as W
import HopfInvariantOne.Algebra.DependentDirectSumGrouping as Group
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex

module At (n d : ℕ) where
  module G = Graded.At n d using (module P; slot-degree; positive; Conditions; Rows; basis)
  Profile = Σ[ q ∈ (Fin n → ℕ) ] W.sumFin n (λ s → suc (q s)) ≡ d
  module M (q : Profile) = Mixed.At n (q .fst)
  Index = Σ[ q ∈ Profile ] M.Rows q
  private
    total : (p : Index) → G.Rows
    total ((q , sum) , z) = M.shape (q , sum) z ,
      (λ s → subst (0 <_) (sym (z s .snd .snd)) zero-<suc) ,
      W.sumFin-cong n _ _ (λ s → z s .snd .snd) ∙ sum
    profile : (r : G.Rows) → Index
    profile (r , pos , deg) = (q , W.sumFin-cong n _ _ (λ s → sym (agree s)) ∙ deg) ,
      (λ s → r s .fst , r s .snd , agree s)
      where
      q = λ s → predℕ (G.slot-degree r s)
      agree : ∀ s → G.slot-degree r s ≡ suc (q s)
      agree s = suc-predℕ (G.slot-degree r s) (λ e → ¬-<-zero (subst (0 <_) e (pos s)))
    sec : ∀ z → profile (total z) ≡ z
    sec z@((q , target) , y) i = ((λ s → shift s i) , weight i) , λ s → y s .fst , y s .snd .fst , equal s i
      where
      shift : ∀ s → fst (fst (profile (total z))) s ≡ q s
      shift s = cong predℕ (y s .snd .snd)
      weight : PathP (λ i → W.sumFin n (λ s → suc (shift s i)) ≡ d) (profile (total z) .fst .snd) target
      weight = isProp→PathP (λ _ → isSetℕ _ _) _ _
      equal : ∀ s → PathP (λ i → Exp.degree 0 (y s .fst) ≡ suc (shift s i))
        (profile (total z) .snd s .snd .snd) (y s .snd .snd)
      equal s = isProp→PathP (λ _ → isSetℕ _ _) _ _
    ret : ∀ r → total (profile r) ≡ r
    ret r = Σ≡Prop (λ _ → isProp× (isPropΠ (λ _ → Cubical.Data.Nat.Order.isProp≤)) (isSetℕ _ _)) refl
  indices : Iso G.Rows Index
  indices = iso profile total sec ret
  private
    module R = Reindex.Reindex G.Rows Index (isoToEquiv indices) Scalars
  module Grouped = Group.At Profile M.Rows (λ _ _ → Scalars)
  native : AbGroupEquiv (BG.N d n) Grouped.Nested.Total
  native = compGroupEquiv (invGroupEquiv G.basis) (compGroupEquiv R.equivalence Grouped.equivalence)
