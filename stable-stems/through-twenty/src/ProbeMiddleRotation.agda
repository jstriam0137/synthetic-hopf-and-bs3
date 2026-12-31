{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeMiddleRotation where

-- Every point of the relative stage is a rotation through the three
-- middle loops once its bottom two tracks are fixed. The higher tracks
-- are retained and impose no choices in these three coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-zero; cup-loop-equivalence)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (K; coordinates; module I)
open import ProbeRotationColumns using (M; d)
import MarkedLowStage

import ProbeMiddleCancellation as R

module Over′ (f : (n : ℕ) → typ (K n) ≃ (pt (K (suc n)) ≡ pt (K (suc n))))
  (e : (n : ℕ) → fst (f n) (pt (K n)) ≡ refl) (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)

  F = fiber∙ low

  High : typ F → typ I.Z → Type
  High u s = (i : Fin 5) → fst C.F.q (fst u , s) (5 + fst i , snd i)
    ≡ pt (K (suc (d (5 + fst i))))

  Middle : typ F → Type
  Middle u = (fst (o (2 , tt)) (fst u) ≡ pt (K 53)) ×
    (fst (o (3 , tt)) (fst u) ≡ pt (K 54)) × (fst (o (4 , tt)) (fst u) ≡ pt (K 55))

  restore : (u : typ F) → Middle u → (s : typ I.Z) → High u s → typ C.next
  fst (restore u μ s h) = fst u , s
  snd (restore u μ s h) j (0 , tt) = fst (snd u j)
  snd (restore u μ s h) j (1 , tt) = snd (snd u j)
  snd (restore u μ s h) j (2 , tt) = fst μ j
  snd (restore u μ s h) j (3 , tt) = fst (snd μ) j
  snd (restore u μ s h) j (4 , tt) = snd (snd μ) j
  snd (restore u μ s h) j (suc (suc (suc (suc (suc i)))) , t) = h (i , t) j

  rotate : typ C.next → typ M → typ C.next
  rotate y m = fst y , snd y ∙ sym (R.Along.λ₀ f e m)

  Captured : typ C.next → (u : typ F) → Middle u → Type
  Captured y u μ = Σ[ s ∈ typ I.Z ] Σ[ h ∈ High u s ] Σ[ m ∈ typ M ]
    rotate (restore u μ s h) m ≡ y

  private
      obtain : (y : typ C.next) (μ : Middle (fst cut y)) → Captured y (fst cut y) μ
      obtain y μ = s , h , D.m , ΣPathP (refl , D.cancel refl refl (λ i → refl))
        where
        s : typ I.Z
        s = snd (fst y)
        h : High (fst cut y) s
        h (i , t) j = snd y j (5 + i , t)
        module D = R.At′ f e (fst C.F.q (fst y)) (snd (restore (fst cut y) μ s h)) (snd y)

  abstract
    capture : (y : typ C.next) (u : typ F) → fst cut y ≡ u → (μ : Middle u) → Captured y u μ
    capture y u p = J (λ u _ → (μ : Middle u) → Captured y u μ) (obtain y) p

module Over = Over′ cup-loop-equivalence cup-loop-zero
