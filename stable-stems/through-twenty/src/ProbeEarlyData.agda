{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeEarlyData where

-- A point at the low cut with just the next three nulls.
-- Reintroducing the integral coordinate gives a full alignment
-- for the comparison of the last five slots.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates; module I)
import MarkedLowStage

import ProbeMiddleCancellation as R

import ProbeMiddleRotation

import ProbeFrontCapture
import ProbeNinthAction

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  open ProbeMiddleRotation.Over X o using (F; Middle; High; restore)
  open ProbeFrontCapture.Over X o using (middle)
  open ProbeNinthAction.On C.F.q using (Core)
  Y = C.next
  Early = Σ[ a ∈ typ F ] Middle a
  early : typ Y → Early
  early y = fst cut y , middle y
  tag : typ Y → typ I.Z
  tag y = snd (fst y)
  align : (y y′ : typ Y) → early y ≡ early y′ → tag y ≡ tag y′ → Core y y′
  align y y′ e t = (λ i → fst (fst (e i)) , t i) , λ where
    (0 , tt) tt → λ i j → fst (snd (fst (e i)) j)
    (1 , tt) tt → λ i j → snd (snd (fst (e i)) j)
    (2 , tt) tt → λ i → fst (snd (e i))
    (3 , tt) tt → λ i → fst (snd (snd (e i)))
    (4 , tt) tt → λ i → snd (snd (snd (e i)))
    (5 , tt) ()
    (6 , tt) ()
    (7 , tt) ()
    (8 , tt) ()
    (9 , tt) ()

  module On (U : Pointed₀) where
    first : (U →∙ Y) → typ U → Early
    first g x = early (fst g x)
    last : (U →∙ Y) → typ U → typ I.Z
    last g x = tag (fst g x)
    aligned : (g g′ : U →∙ Y) → first g ≡ first g′ → last g ≡ last g′ →
      (x : typ U) → Core (fst g x) (fst g′ x)
    aligned g g′ e t x = align (fst g x) (fst g′ x) (funExt⁻ e x) (funExt⁻ t x)
