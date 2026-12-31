{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedProjectiveIntegral where

-- A section of reduction on the even part of the mod-two cohomology
-- of each suspension of a pair of complex projective spaces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
import Cubical.Foundations.HLevels

open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import ProbePairIntegral using (pair; even)
open import TowerProbeBase using (B; module L)
import SuspendedReduction as S
import SphereReductionDomain

module In (j : ℕ) where
  private
    m = even j
    n = 2 + m
    module A = SphereReductionDomain.At (suc m)
    abstract
      reflects : (f : B →∙ K n) (x : fst (H B n)) → ∣ fst f ∣₂ ≡ ST.map fst x → ∣ f ∣₂ ≡ x
      reflects f = ST.elim (λ x → isProp→isSet
        (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
        (λ g p → T.rec (ST.squash₂ _ _) (λ t → cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) t)) (Iso.fun ST.PathIdTrunc₀Iso p))

      inverse : (k : ℕ) (u : fst (H (L.U k) (k + n))) →
        fst (L.rise k n) (fst (L.descend k n) u) ≡ u
      inverse zero u = refl
      inverse (suc k) u = cong (fst (L.S.up k n {A = L.U k}))
        (inverse k (fst (L.S.down k n {A = L.U k}) u)) ∙ L.S.up-down k n {A = L.U k} u

      base : (x : fst (H B n)) → Σ[ u ∈ (B →∙ A.Z) ] ∣ A.s ∘∙ u ∣₂ ≡ x
      base x = fst h , reflects (A.s ∘∙ fst h) x (snd h)
        where
        h : Σ[ u ∈ (B →∙ A.Z) ] ∣ fst (A.s ∘∙ u) ∣₂ ≡ ST.map fst x
        h = pair j (ST.map fst x)

  Mark : (k : ℕ) → fst (H (L.U k) (k + n)) → Type
  Mark k x = Σ[ f ∈ (L.U k →∙ coHomK-ptd (k + n)) ] ∣ S.reduce (k + n) ∘∙ f ∣₂ ≡ x
  abstract
    section : (k : ℕ) (x : fst (H (L.U k) (k + n))) → Mark k x
    section k x = M.raise k , M.agrees k ∙ cong (fst (L.rise k n)) (snd h) ∙ inverse k x
      where
      y : fst (H B n)
      y = fst (L.descend k n) x
      h : Σ[ u ∈ (B →∙ A.Z) ] ∣ A.s ∘∙ u ∣₂ ≡ y
      h = base y
      module M = S.From B n (m , +-comm m 2) (fst h)
