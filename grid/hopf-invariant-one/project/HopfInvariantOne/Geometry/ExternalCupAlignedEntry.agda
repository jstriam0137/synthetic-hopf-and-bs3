{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalCupAlignedEntry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as L
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H
import HopfInvariantOne.Geometry.FiniteExternalCupChartSum as Chart
import HopfInvariantOne.Geometry.ExternalCupNormalizedUnit as U
import HopfInvariantOne.Geometry.ExternalCupDiagonalGroups as D
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) where
  G = Ring→AbGroup R
  module C = U.At Y R using (W; unit; Normal; homogeneous; raw; evaluates)
  module Ch = Chart.At Y R using (at-degree; Target)
  module Dg = D.At G using (Group; diagonal)
  aligned : (p q d : ℕ) (e : p +' q ≡ d) (b : typ (C.W q)) → EM∙ G p →∙ C.W d
  aligned p q d e b .fst a y = subst (EM G) e (C.raw p q b .fst a y)
  aligned p q d e b .snd = funExt λ y → cong (subst (EM G) e) (funExt⁻ (C.raw p q b .snd) y) ∙ fromPathP (λ j → 0ₖ {G = G} (e j))
  source : (k p : ℕ) → k ≡ p → G .fst → Dg.Group k p
  source k p a s = subst (Dg.Group k) a (Dg.diagonal k .fst s)
  private
    aligned-unit : (k q d : ℕ) (e : k +' q ≡ d) (b : typ (C.W q)) → C.Normal q b →
      H.action k (aligned k q d e b) (Dg.diagonal k .fst C.unit) ≡ Ch.at-degree k q d e .fst ST.∣ b ∣₂
    aligned-unit k q d e b normal = J (λ d e → H.action k (aligned k q d e b) (Dg.diagonal k .fst C.unit) ≡ Ch.at-degree k q d e .fst ST.∣ b ∣₂)
      (cong (λ c → H.action k c (Dg.diagonal k .fst C.unit)) (→∙Homogeneous≡ (C.homogeneous (k +' q))
        (funExt λ a → funExt λ y → transportRefl (C.raw k q b .fst a y))) ∙ C.evaluates k q b normal ∙ sym (transportRefl _)) e
  reads-unit : (k p q h d : ℕ) (a : k ≡ p) (v : q ≡ h) (e : p +' q ≡ d) (w : k +' h ≡ d)
    (b : typ (C.W q)) → C.Normal q b → H.action k (aligned p q d e b) (source k p a C.unit)
      ≡ Ch.at-degree k h d w .fst (subst (λ j → coHom j G Y) v ST.∣ b ∣₂)
  reads-unit k p q h d a v = J (λ p a → (e : p +' q ≡ d) (w : k +' h ≡ d) (b : typ (C.W q)) → C.Normal q b →
      H.action k (aligned p q d e b) (source k p a C.unit) ≡ Ch.at-degree k h d w .fst (subst (λ j → coHom j G Y) v ST.∣ b ∣₂))
    (J (λ h v → (e : k +' q ≡ d) (w : k +' h ≡ d) (b : typ (C.W q)) → C.Normal q b →
      H.action k (aligned k q d e b) (source k k refl C.unit) ≡ Ch.at-degree k h d w .fst (subst (λ j → coHom j G Y) v ST.∣ b ∣₂))
      (λ e w b normal → cong (H.action k (aligned k q d e b)) (transportRefl (Dg.diagonal k .fst C.unit))
        ∙ aligned-unit k q d e b normal ∙ cong (λ f → Ch.at-degree k q d f .fst ST.∣ b ∣₂) (isSetℕ _ _ e w)
        ∙ cong (Ch.at-degree k q d w .fst) (sym (transportRefl ST.∣ b ∣₂))) v) a
  source-zero : (k p : ℕ) (a : k ≡ p) → source k p a (0ₖ {G = G} 0) ≡ ST.∣ pt (Loops k (EM∙ G p)) ∣₂
  source-zero k p a = cong (subst (Dg.Group k) a) (cong ST.∣_∣₂ (L.raise (EM∙ G) EM→ΩEM+1∙ k .snd)) ∙
    fromPathP (λ i → ST.∣ pt (Loops k (EM∙ G (a i))) ∣₂)
  target-zero : (k h d : ℕ) (w : k +' h ≡ d) → Ch.at-degree k h d w .fst (0ₕ h) ≡ ST.∣ pt (Loops k (C.W d)) ∣₂
  target-zero k h d w = cong (subst (Ch.Target k) w) (cong ST.∣_∣₂ (L.raise (λ j → C.W (j +' h)) (U.At.Ch.up Y R h) k .snd)) ∙
    fromPathP (λ i → ST.∣ pt (Loops k (C.W (w i))) ∣₂)
