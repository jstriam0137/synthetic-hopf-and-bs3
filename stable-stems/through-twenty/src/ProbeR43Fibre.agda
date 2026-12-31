{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Fibre where

-- The two comparison classes and their common residual map use
-- the same uniquely determined component of the projective path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (squash₂; rec)
open import ProbeCalibratedBasis using (top; R)
open import TowerProbeComparison using (X)
open import ProbeR43Square using (Bridge; module Choice; z; square; module With)
open import PointwiseProbeNull using (module P)
open import ProbeCalibratedSpace using (module Using)
open import AdamsTerms using (H)
import R43SecondarySquare as S
import R43Fibre
import ProbeChosenIntegral
import FibreBoundaryNaturality
import EMTrackClass
import Cubical.HITs.PropositionalTruncation as T
open import ProbeR43Square using (exists)

module A = Using.From ProbeChosenIntegral.chosen P.U⁺ P.project
open A using (W; D; f; π; to-X)
module N = FibreBoundaryNaturality.Over f
module C (k : ℕ) = EMTrackClass.At ℤ/2 k

private
  null : (d : typ D) → z (fst to-X d) ≡ pt S.I.Z
  null d = cong fst (snd (fst (fst d)))
  module L (h : Bridge) = R43Fibre.On f (λ d → z (fst to-X d)) null
    (λ d → square h (fst to-X d))

abstract
  τ₀ : Bridge → fst (H W 53)
  τ₀ h = L.first h
  ι₀ : Bridge → fst (H W 54)
  ι₀ h = L.second h
  ξ₀ : Bridge → fst (H X 60)
  ξ₀ h = C.class 59 X (With.defect h)
  coordinates₁ : (h : Bridge) → τ₀ h ≡ C.class 52 W (L.B₁.value h)
  coordinates₁ h = refl
  coordinates₂ : (h : Bridge) → ι₀ h ≡ C.class 53 W (L.B₂.value h)
  coordinates₂ h = refl
  representative : (h : Bridge) → ξ₀ h ≡ C.class 59 X (With.defect h)
  representative h = refl
  b₁ : (h : Bridge) → N.Boundary 53 (τ₀ h) top
  b₁ h = L.reads₁ h
  b₂ : (h : Bridge) → N.Boundary 54 (ι₀ h) R
  b₂ h = L.reads₂ h

open import Cubical.Algebra.AbGroup.Base
τ : fst (H W 53)
τ = rec {B = fst (H W 53)} {A = Bridge} (AbGroupStr.is-set (snd (H W 53))) τ₀ Choice.chosen
ι : fst (H W 54)
ι = rec {B = fst (H W 54)} {A = Bridge} (AbGroupStr.is-set (snd (H W 54))) ι₀ Choice.chosen

ω : fst (H X 60)
ω = rec {B = fst (H X 60)} {A = Bridge} (AbGroupStr.is-set (snd (H X 60))) ξ₀ Choice.chosen

abstract
  agree₁ : (h : Bridge) → τ ≡ τ₀ h
  agree₁ h = cong (rec (AbGroupStr.is-set (snd (H W 53))) τ₀) (Choice.agrees h)

  agree₂ : (h : Bridge) → ι ≡ ι₀ h
  agree₂ h = cong (rec (AbGroupStr.is-set (snd (H W 54))) ι₀) (Choice.agrees h)

  agree₃ : (h : Bridge) → ω ≡ ξ₀ h
  agree₃ h = cong (rec (AbGroupStr.is-set (snd (H X 60))) ξ₀) (Choice.agrees h)

  boundary₁ : N.Boundary 53 τ top
  boundary₁ = T.rec (squash₂ _ _) (λ h → b₁ h ∙
    cong (fst (N.C.connecting 53)) (sym (agree₁ h))) exists
  boundary₂ : N.Boundary 54 ι R
  boundary₂ = T.rec (squash₂ _ _) (λ h → b₂ h ∙
    cong (fst (N.C.connecting 54)) (sym (agree₂ h))) exists

module Realize (h : Bridge) where
  first = L.B₁.value h
  second = L.B₂.value h
  abstract
    reads₁ : C.class 52 W first ≡ τ
    reads₁ = sym (agree₁ h ∙ coordinates₁ h)
    reads₂ : C.class 53 W second ≡ ι
    reads₂ = sym (agree₂ h ∙ coordinates₂ h)
    reads₃ : C.class 59 X (With.defect h) ≡ ω
    reads₃ = sym (agree₃ h ∙ representative h)
    formula : (w : typ W) → S.row (first w) (second w) ≡ With.defect h (fst π w)
    formula = L.formula h
