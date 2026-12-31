{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsEight where

-- The first eight finite Adams layers over S³². All choices of
-- geometric lifts are retained, and existence uses only finite choice.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsExtension using (Stage; module Extend)
open import AdamsAugmentation using (module Origin)
open import AdamsProfiles
open import SteenrodBasisCoverage using (holds)
import AdamsAdvance as Proof
open import AdamsResolution

T₀ = Cubical.Data.Unit.Unit

x₀ : T₀ → Stage 22 31 P0 P0 R0
x₀ _ = Origin.X , Origin.o , Origin.ready , Origin.presented

exists₀ : T.∥ T₀ ∥₁
exists₀ = T.∣ tt ∣₁

module Step₁ = Extend 22 30 P0 P0 P1 R0 R1 C0.start h0
  tt (holds C0.cycles) Origin.positive
  (9 , refl) (8 , refl) (7 , refl) using (Choice; exists; next; module M)

T₁ = Σ[ t ∈ T₀ ] Step₁.Choice (x₀ t)

x₁ : T₁ → Stage 22 30 P0 P1 R1
x₁ t = Step₁.next (x₀ (fst t)) (snd t)

abstract
  exists₁ : T.∥ T₁ ∥₁
  exists₁ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₁.exists (x₀ t))) exists₀

module Step₂ = Extend 22 29 P0 P1 P2 R1 R2 h0 h1
  tt (holds C1.cycles) (Proof.Certificate.by-check 22 P0 P1 P2 R1 R2 h0 h1 C1.contract)
  (8 , refl) (7 , refl) (6 , refl) using (Choice; exists; next; module M)

T₂ = Σ[ t ∈ T₁ ] Step₂.Choice (x₁ t)

x₂ : T₂ → Stage 22 29 P1 P2 R2
x₂ t = Step₂.next (x₁ (fst t)) (snd t)

abstract
  exists₂ : T.∥ T₂ ∥₁
  exists₂ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₂.exists (x₁ t))) exists₁

module Step₃ = Extend 22 28 P1 P2 P3 R2 R3 h1 h2
  tt (holds C2.cycles) (Proof.Certificate.by-check 22 P1 P2 P3 R2 R3 h1 h2 C2.contract)
  (7 , refl) (6 , refl) (5 , refl) using (Choice; exists; next; module M)

T₃ = Σ[ t ∈ T₂ ] Step₃.Choice (x₂ t)

x₃ : T₃ → Stage 22 28 P2 P3 R3
x₃ t = Step₃.next (x₂ (fst t)) (snd t)

abstract
  exists₃ : T.∥ T₃ ∥₁
  exists₃ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₃.exists (x₂ t))) exists₂

module Step₄ = Extend 22 27 P2 P3 P4 R3 R4 h2 h3
  tt (holds C3.cycles) (Proof.Certificate.by-check 22 P2 P3 P4 R3 R4 h2 h3 C3.contract)
  (6 , refl) (5 , refl) (4 , refl) using (Choice; exists; next; module M)

T₄ = Σ[ t ∈ T₃ ] Step₄.Choice (x₃ t)

x₄ : T₄ → Stage 22 27 P3 P4 R4
x₄ t = Step₄.next (x₃ (fst t)) (snd t)

abstract
  exists₄ : T.∥ T₄ ∥₁
  exists₄ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₄.exists (x₃ t))) exists₃

module Step₅ = Extend 22 26 P3 P4 P5 R4 R5 h3 h4
  tt (holds C4.cycles) (Proof.Certificate.by-check 22 P3 P4 P5 R4 R5 h3 h4 C4.contract)
  (5 , refl) (4 , refl) (3 , refl) using (Choice; exists; next; module M)

T₅ = Σ[ t ∈ T₄ ] Step₅.Choice (x₄ t)

x₅ : T₅ → Stage 22 26 P4 P5 R5
x₅ t = Step₅.next (x₄ (fst t)) (snd t)

abstract
  exists₅ : T.∥ T₅ ∥₁
  exists₅ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₅.exists (x₄ t))) exists₄

module Step₆ = Extend 22 25 P4 P5 P6 R5 R6 h4 h5
  tt (holds C5.cycles) (Proof.Certificate.by-check 22 P4 P5 P6 R5 R6 h4 h5 C5.contract)
  (4 , refl) (3 , refl) (2 , refl) using (Choice; exists; next; module M)

T₆ = Σ[ t ∈ T₅ ] Step₆.Choice (x₅ t)

x₆ : T₆ → Stage 22 25 P5 P6 R6
x₆ t = Step₆.next (x₅ (fst t)) (snd t)

abstract
  exists₆ : T.∥ T₆ ∥₁
  exists₆ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₆.exists (x₅ t))) exists₅

module Step₇ = Extend 22 24 P5 P6 P7 R6 R7 h5 h6
  tt (holds C6.cycles) (Proof.Certificate.by-check 22 P5 P6 P7 R6 R7 h5 h6 C6.contract)
  (3 , refl) (2 , refl) (1 , refl) using (Choice; exists; next; module M)

T₇ = Σ[ t ∈ T₆ ] Step₇.Choice (x₆ t)

x₇ : T₇ → Stage 22 24 P6 P7 R7
x₇ t = Step₇.next (x₆ (fst t)) (snd t)

abstract
  exists₇ : T.∥ T₇ ∥₁
  exists₇ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₇.exists (x₆ t))) exists₆

module Step₈ = Extend 22 23 P6 P7 P8 R7 R8 h6 h7
  tt (holds C7.cycles) (Proof.Certificate.by-check 22 P6 P7 P8 R7 R8 h6 h7 C7.contract)
  (2 , refl) (1 , refl) (0 , refl) using (Choice; exists; next; module M)

T₈ = Σ[ t ∈ T₇ ] Step₈.Choice (x₇ t)

x₈ : T₈ → Stage 22 23 P7 P8 R8
x₈ t = Step₈.next (x₇ (fst t)) (snd t)

abstract
  exists₈ : T.∥ T₈ ∥₁
  exists₈ = T.rec T.squash₁ (λ t → T.map (t ,_) (Step₈.exists (x₇ t))) exists₇
