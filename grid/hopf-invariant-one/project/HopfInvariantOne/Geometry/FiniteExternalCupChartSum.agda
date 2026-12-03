{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupChartSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as C
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H
import HopfInvariantOne.Geometry.FiniteExternalCupRaisedSum as Raise
import HopfInvariantOne.Geometry.ExternalCupMappingChart as Chart
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) where
  G = Ring→AbGroup R
  module M = Chart.At Y R using (module M; chart; classes; up)
  module S (q : ℕ) = C.Sum Y G q
  Target : ℕ → ℕ → Type₀
  Target k d = H.Πₖ k (S.W d)
  sum : (k d n : ℕ) → (F.Fin n → Target k d) → Target k d
  sum zero d = S.total-class d
  sum (suc k) d = H.GroupSum.sum k (S.W d)
  private
    first : (q : ℕ) (a b : typ (S.W q)) → M.up q 0 .fst (S.plus q a b) ≡ M.up q 0 .fst a ∙ M.up q 0 .fst b
    first zero = Raise.At.first Y R zero
    first (suc q) = Raise.At.first Y R (suc q)
    module Raised (q : ℕ) = Raise.Tower (λ j → S.W (j +' q)) (M.up q) (S.plus q) (first q)
    binary : (k q : ℕ) (a b : coHom q G Y) → M.classes q (suc k) .fst (AbGroupStr._+_ (coHomGr q G Y .snd) a b)
      ≡ H.GroupSum.add k (S.W (suc k +' q)) (M.classes q (suc k) .fst a) (M.classes q (suc k) .fst b)
    binary k q = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ a b → cong ST.∣_∣₂ (Raised.add q k a b)
  carries : (k q n : ℕ) (a : F.Fin n → coHom q G Y) →
    M.classes q k .fst (S.total-class q n a) ≡ sum k (k +' q) n (λ i → M.classes q k .fst (a i))
  carries zero q n a = neutral (S.total-class q n a) ∙ cong (S.total-class q n) (funExt λ i → sym (neutral (a i)))
    where
    neutral : (x : coHom q G Y) → M.classes q 0 .fst x ≡ x
    neutral = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
  carries (suc k) q zero a = cong ST.∣_∣₂ (Raised.raised q (suc k) .snd)
  carries (suc k) q (suc n) a = binary k q (a F.zero) (S.total-class q n (λ i → a (F.suc i)))
    ∙ cong (H.GroupSum.add k (S.W (suc k +' q)) (M.classes q (suc k) .fst (a F.zero))) (carries (suc k) q n (λ i → a (F.suc i)))
  at-degree : (k q d : ℕ) → k +' q ≡ d → coHom q G Y ≃ Target k d
  at-degree k q d e = compEquiv (M.classes q k) (pathToEquiv (cong (Target k) e))
  natural : (k q d : ℕ) (e : k +' q ≡ d) (n : ℕ) (a : F.Fin n → coHom q G Y) →
    at-degree k q d e .fst (S.total-class q n a) ≡ sum k d n (λ i → at-degree k q d e .fst (a i))
  natural k q d e n a = J (λ d e → at-degree k q d e .fst (S.total-class q n a) ≡ sum k d n (λ i → at-degree k q d e .fst (a i)))
    (transportRefl (M.classes q k .fst (S.total-class q n a)) ∙ carries k q n a
      ∙ cong (sum k (k +' q) n) (funExt λ i → sym (transportRefl (M.classes q k .fst (a i))))) e
