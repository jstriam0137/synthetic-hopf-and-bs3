{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeProjectiveSection where

-- The two-projective-space component of the probe admits a
-- specified integral representative of every degree-63 class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import AdamsTerms using (H)
open IsGroupHom

open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.Truncation as Tr
open import TowerProbeBase using (B)

open import TowerProbeBase using (P; module L)
import ProbePairIntegral
import ProbeTwoReduction
import SphereReductionDomain
import SuspendedReduction

private module J = SphereReductionDomain.At 19 using (Z; s)
private module T₆₃ = SphereReductionDomain.At 62 using (Z; s)

private
  module N = ProbeTwoReduction.N using (Represents)
  private-lift : (u : fst (H B 20)) → N.Represents 18 (ST.map fst u)
  private-lift u = ProbePairIntegral.pair 9 (ST.map fst u)

  bottom : (u : fst (H B 20)) → B →∙ J.Z
  bottom u = fst (private-lift u)

  abstract
    base : (u : fst (H B 20)) → ∣ J.s ∘∙ bottom u ∣₂ ≡ u
    base = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      T.rec (ST.squash₂ _ _) (λ h → cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 20) h))
        (Iso.fun ST.PathIdTrunc₀Iso (snd (private-lift ∣ u ∣₂)))

    inverse : (k : ℕ) (u : fst (H (L.U k) (k + 20))) →
      fst (L.rise k 20) (fst (L.descend k 20) u) ≡ u
    inverse zero u = refl
    inverse (suc k) u = cong (fst (L.S.up k 20 {A = L.U k}))
      (inverse k (fst (L.S.down k 20 {A = L.U k}) u)) ∙ L.S.up-down k 20 {A = L.U k} u

    realize : (u : fst (H B 20)) → Σ[ f ∈ (P →∙ T₆₃.Z) ]
      ∣ T₆₃.s ∘∙ f ∣₂ ≡ fst (L.rise 43 20) u
    realize u = R.raise 43 , (R.agrees 43 ∙ cong (fst (L.rise 43 20)) (base u))
      where
      module R = SuspendedReduction.From B 20 (18 , refl) (bottom u)

abstract
  section : (x : fst (H P 63)) → Σ[ f ∈ (P →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ f ∣₂ ≡ x
  section x = fst y , (snd y ∙ inverse 43 x)
    where
    y : Σ[ f ∈ (P →∙ T₆₃.Z) ] ∣ T₆₃.s ∘∙ f ∣₂ ≡ fst (L.rise 43 20) (fst (L.descend 43 20) x)
    y = realize (fst (L.descend 43 20) x)
