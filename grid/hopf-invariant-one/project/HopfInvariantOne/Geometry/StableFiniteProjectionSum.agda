{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StableFiniteProjectionSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective; iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (FinData≃Fin)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙; coHomHom∙)
open import HopfInvariantOne.Algebra.CosimplicialDifferential using (module Summation; module HomSummation)
open import HopfInvariantOne.Geometry.FiniteProductCohomologyRange
  using (FiniteProduct∙; coordinate-inclusion; coordinate-at-self; coordinate-away)
import HopfInvariantOne.Geometry.StableFiniteProductCoordinates as Stable
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

private
  module Sparse (G : AbGroup ℓ-zero) where
    module H = AbGroupStr (G .snd)
    open Summation G
    zeros : (n : ℕ) (v : F.Fin n → G .fst) → (∀ i → v i ≡ H.0g) → sumFin n v ≡ H.0g
    zeros zero v h = refl
    zeros (suc n) v h = cong₂ H._+_ (h F.zero) (zeros n _ (λ i → h (F.suc i))) ∙ H.+IdR H.0g
    only : (n : ℕ) (v : F.Fin n → G .fst) (j : F.Fin n)
      → ((i : F.Fin n) → (i ≡ j → Empty.⊥) → v i ≡ H.0g) → sumFin n v ≡ v j
    only (suc n) v F.zero h = cong (H._+_ (v F.zero)) (zeros n _ (λ i → h (F.suc i) (λ eq → FP.znots (sym eq)))) ∙ H.+IdR _
    only (suc n) v (F.suc j) h = cong₂ H._+_ (h F.zero FP.znots)
      (only n _ j (λ i ne → h (F.suc i) (λ eq → ne (FP.injSucFin eq)))) ∙ H.+IdL _

module At (G : AbGroup ℓ-zero) (d k : ℕ) (range : suc d ≤ suc k + suc k)
  (n : ℕ) (A : Fin n → Pointed₀) (connected : (i : Fin n) → isConnected (2 + k) (typ (A i))) where
  P = FiniteProduct∙ A
  H : Pointed₀ → AbGroup ℓ-zero
  H X = coHomRedGr d G X
  family = ΠAbGroup (λ i → H (A i))
  module C = Stable.Comparison G d k range using (finite-cohomology-equivalence; coordinate-computation)
  chart = C.finite-cohomology-equivalence n A connected
  projection : (i : Fin n) → P →∙ A i
  projection i = (λ v → v i) , refl
  inc = coordinate-inclusion A
  enumeration = FinData≃Fin n
  private
    e = enumeration .fst
    module T = Exact.Functor G d using (compose; homotopy; identity; constant)
  synthesize : family .fst → H P .fst
  synthesize v = Summation.sumFin (H P) n (λ i → coHomFun∙ d (projection (e i)) (v (e i)))
  abstract
    diagonal : (j : Fin n) (x : H (A j) .fst) → coHomFun∙ d (inc j) (coHomFun∙ d (projection j) x) ≡ x
    diagonal j x = T.compose (inc j) (projection j) x
      ∙ T.homotopy _ (idfun∙ (A j)) (coordinate-at-self A j) x ∙ T.identity (A j) x
    off-diagonal : (i j : Fin n) (ne : i ≡ j → Empty.⊥) (x : H (A i) .fst)
      → coHomFun∙ d (inc j) (coHomFun∙ d (projection i) x) ≡ AbGroupStr.0g (H (A j) .snd)
    off-diagonal i j ne x = T.compose (inc j) (projection i) x
      ∙ T.homotopy _ (const∙ (A j) (A i)) (coordinate-away A j i (λ p → ne (sym p))) x ∙ T.constant (A j) (A i) x
    split : (v : family .fst) → chart .fst .fst (synthesize v) ≡ v
    split v = funExt λ j → subst (λ p → chart .fst .fst (synthesize v) p ≡ v p)
      (secEq enumeration j) (at (invEq enumeration j))
      where
      at : (j : F.Fin n) → chart .fst .fst (synthesize v) (e j) ≡ v (e j)
      at j = C.coordinate-computation n A connected (synthesize v) (e j)
        ∙ HomSummation.preserves-sum (coHomHom∙ d (inc (e j))) n _
        ∙ Sparse.only (H (A (e j))) n _ j (λ i ne → off-diagonal (e i) (e j)
          (λ p → ne (isoFunInjective (equivToIso enumeration) _ _ p)) (v (e i)))
        ∙ diagonal (e j) (v (e j))
    reconstruct : (x : H P .fst) → synthesize (chart .fst .fst x) ≡ x
    reconstruct x = isoFunInjective (equivToIso (chart .fst)) _ _ (split (chart .fst .fst x))
  equivalence : AbGroupEquiv family (H P)
  equivalence .fst = isoToEquiv (iso synthesize (chart .fst .fst) reconstruct split)
  equivalence .snd = makeIsGroupHom λ x y → Summation.sum-cong (H P) n _ _
    (λ i → IsGroupHom.pres· (coHomHom∙ d (projection (e i)) .snd) (x (e i)) (y (e i))) ∙ Summation.sum-additive (H P) n _ _
