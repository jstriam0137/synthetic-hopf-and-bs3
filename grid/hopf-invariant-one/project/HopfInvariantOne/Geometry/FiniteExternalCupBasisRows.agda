{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupBasisRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (second-in-isEquiv-comp→isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as C
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H
import HopfInvariantOne.Geometry.FiniteExternalCupSurvivors as Src
import HopfInvariantOne.Geometry.FiniteExternalCupChartSum as Chart
import HopfInvariantOne.Geometry.FiniteExternalCupCriterion as Whitehead
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i +' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) where
  G = Ring→AbGroup R
  module Cup = C.At Y R d n p q degree basis using (X; column; Φ; module S; π₀)
  module Map = H.At Y R d n p q degree basis using (positive)
  module S (k : ℕ) = Src.At G n p k using (Label; insert; module To)
  module T (k : ℕ) = S.To k Cup.S.W Cup.column using (component; coefficient)
  module Ch = Chart.At Y R using (sum; module S; at-degree; natural)
  module Wh = Whitehead.At Y R d n p q degree basis using (recognizes)
  Scalars : ℕ → Type₀
  Scalars k = S.Label k → G .fst
  row : (k : ℕ) → Scalars k → H.Πₖ k Cup.S.W
  row k z = Ch.sum k d n (T.coefficient k z)
  computes : (k : ℕ) (z : Scalars k) → H.action k Cup.Φ (S.insert k .fst z) ≡ row k z
  computes zero z = Cup.π₀ (S.insert 0 .fst z) ∙ cong (Ch.sum 0 d n) (funExt (T.component 0 z))
  computes (suc k) z = Map.positive k (S.insert (suc k) .fst z)
    ∙ cong (Ch.sum (suc k) d n) (funExt (T.component (suc k) z))
  module InDegree (k h : ℕ) (e : k +' h ≡ d)
    (terms : Scalars k → F.Fin n → coHom h G Y)
    (entries : (z : Scalars k) (i : F.Fin n) → T.coefficient k z i ≡ Ch.at-degree k h d e .fst (terms z i)) where
    synthesis : Scalars k → coHom h G Y
    synthesis z = Ch.S.total-class h n (terms z)
    represents : (z : Scalars k) → H.action k Cup.Φ (S.insert k .fst z) ≡ Ch.at-degree k h d e .fst (synthesis z)
    represents z = computes k z ∙ cong (Ch.sum k d n) (funExt (entries z)) ∙ sym (Ch.natural k h d e n (terms z))
    detects : isEquiv synthesis → isEquiv (H.action k Cup.Φ)
    detects basis-equiv = second-in-isEquiv-comp→isEquiv (S.insert k .fst) (H.action k Cup.Φ)
      (λ z → Ch.at-degree k h d e .fst (synthesis z)) (S.insert k .snd)
      (compEquiv (synthesis , basis-equiv) (Ch.at-degree k h d e) .snd) (funExt λ z → sym (represents z))
  complete : (h : (k : ℕ) → k ≤ d → ℕ) (complement : (k : ℕ) (u : k ≤ d) → k +' h k u ≡ d)
    (terms : (k : ℕ) (u : k ≤ d) → Scalars k → F.Fin n → coHom (h k u) G Y)
    (entries : (k : ℕ) (u : k ≤ d) (z : Scalars k) (i : F.Fin n) →
      T.coefficient k z i ≡ Ch.at-degree k (h k u) d (complement k u) .fst (terms k u z i)) →
    ((k : ℕ) (u : k ≤ d) → isEquiv (λ z → Ch.S.total-class (h k u) n (terms k u z))) → isEquiv (Cup.Φ .fst)
  complete h complement terms entries equiv = Wh.recognizes λ k u →
    InDegree.detects k (h k u) (complement k u) (terms k u) (entries k u) (equiv k u)
