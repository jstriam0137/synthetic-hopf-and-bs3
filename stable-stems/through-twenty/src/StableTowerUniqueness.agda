{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableTowerUniqueness where

-- For the fixed profiles and incidences, any two choices of the
-- twelve-stage Adams tower are merely equal, including the observations.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module AdamsRealizationUniqueness where
  -- For a fixed finite resolution, different geometric lifts at a stage
  -- give the same components. No coherent choice of homotopies is required.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Nat.Order using (_<_; _≤_)
  open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
  open import Cubical.Data.Sigma using (Σ≡Prop; ΣPathP)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
  open import SteenrodChains
  open import SteenrodBasisCoverage
  open import AdamsStage
  import AdamsObservation

  SameComponent : ∀ {ℓ} → Type ℓ → Type ℓ
  SameComponent X = (x y : X) → T.∥ x ≡ y ∥₁

  extend : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : X → Type ℓ'} →
    SameComponent X → ((x : X) → SameComponent (Y x)) → SameComponent (Σ X Y)
  extend {Y = Y} base step (x , a) (y , b) = T.rec T.squash₁
    (λ p → T.map (λ q → ΣPathP (p , toPathP q)) (step y (subst Y p a) b)) (base x y)

  module At (b D : ℕ) (w : Window b D) (P Q : Profile) (r : Rows)
    (indices : True (Tests.degrees Q D))
    (graded : (i : ℕ) → i < count Q → True (all (good P (shift Q i)) (r i)))
    (X : Pointed₀) (o : Spots P (suc b) X) (ready : State.Ready P (suc b) X o D) where
    private module M = AdamsObservation.Build b D w P Q r indices graded X o ready

    abstract
      component : (i : M.B.Idx) → SameComponent (M.Choice i)
      component i (f , p) (g , q) = T.map (Σ≡Prop (λ _ → S.squash₂ _ _))
        (Iso.fun S.PathIdTrunc₀Iso
          (isInjective→isMono (M.δ u h) (M.mono u h) {x = S.∣ f ∣₂} {y = S.∣ g ∣₂} (p ∙ sym q)))
        where
        u : ℕ
        u = shift Q (fst i)
        h : u ≤ D
        h = M.high (fst i) (<ᵗ→< (snd i))

      unique : SameComponent M.Realization
      unique v w = T.map funExt (finite-choice (λ i → v i ≡ w i) (λ i → component i (v i) (w i)))

open import Cubical.Data.Unit using (tt)
open AdamsRealizationUniqueness
open import StableProfiles
open import StableResolution
open import StableTower
open import SteenrodBasisCoverage using (holds)
import AdamsAdvance as Proof

abstract
  step₀ : SameComponent T₀
  step₀ _ _ = T.∣ refl ∣₁

  step₁ : SameComponent T₁
  step₁ = extend step₀ λ t → At.unique 44 32 (11 , refl) P0 P1 R1 tt
    (Proof.Certificate.grades 32 P0 P0 P1 R0 R1 C0.start h0 (holds C0.cycles))
    (fst (x₀ t)) (fst (snd (x₀ t))) (fst (snd (snd (x₀ t))))

  step₂ : SameComponent T₂
  step₂ = extend step₁ λ t → At.unique 43 32 (10 , refl) P1 P2 R2 tt
    (Proof.Certificate.grades 32 P0 P1 P2 R1 R2 h0 h1 (holds C1.cycles))
    (fst (x₁ t)) (fst (snd (x₁ t))) (fst (snd (snd (x₁ t))))

  step₃ : SameComponent T₃
  step₃ = extend step₂ λ t → At.unique 42 32 (9 , refl) P2 P3 R3 tt
    (Proof.Certificate.grades 32 P1 P2 P3 R2 R3 h1 h2 (holds C2.cycles))
    (fst (x₂ t)) (fst (snd (x₂ t))) (fst (snd (snd (x₂ t))))

  step₄ : SameComponent T₄
  step₄ = extend step₃ λ t → At.unique 41 32 (8 , refl) P3 P4 R4 tt
    (Proof.Certificate.grades 32 P2 P3 P4 R3 R4 h2 h3 (holds C3.cycles))
    (fst (x₃ t)) (fst (snd (x₃ t))) (fst (snd (snd (x₃ t))))

  step₅ : SameComponent T₅
  step₅ = extend step₄ λ t → At.unique 40 32 (7 , refl) P4 P5 R5 tt
    (Proof.Certificate.grades 32 P3 P4 P5 R4 R5 h3 h4 (holds C4.cycles))
    (fst (x₄ t)) (fst (snd (x₄ t))) (fst (snd (snd (x₄ t))))

  step₆ : SameComponent T₆
  step₆ = extend step₅ λ t → At.unique 39 32 (6 , refl) P5 P6 R6 tt
    (Proof.Certificate.grades 32 P4 P5 P6 R5 R6 h4 h5 (holds C5.cycles))
    (fst (x₅ t)) (fst (snd (x₅ t))) (fst (snd (snd (x₅ t))))

  step₇ : SameComponent T₇
  step₇ = extend step₆ λ t → At.unique 38 32 (5 , refl) P6 P7 R7 tt
    (Proof.Certificate.grades 32 P5 P6 P7 R6 R7 h5 h6 (holds C6.cycles))
    (fst (x₆ t)) (fst (snd (x₆ t))) (fst (snd (snd (x₆ t))))

  step₈ : SameComponent T₈
  step₈ = extend step₇ λ t → At.unique 37 32 (4 , refl) P7 P8 R8 tt
    (Proof.Certificate.grades 32 P6 P7 P8 R7 R8 h6 h7 (holds C7.cycles))
    (fst (x₇ t)) (fst (snd (x₇ t))) (fst (snd (snd (x₇ t))))

  step₉ : SameComponent T₉
  step₉ = extend step₈ λ t → At.unique 36 32 (3 , refl) P8 P9 R9 tt
    (Proof.Certificate.grades 32 P7 P8 P9 R8 R9 h7 h8 (holds C8.cycles))
    (fst (x₈ t)) (fst (snd (x₈ t))) (fst (snd (snd (x₈ t))))

  step₁₀ : SameComponent T₁₀
  step₁₀ = extend step₉ λ t → At.unique 35 32 (2 , refl) P9 P10 R10 tt
    (Proof.Certificate.grades 32 P8 P9 P10 R9 R10 h8 h9 (holds C9.cycles))
    (fst (x₉ t)) (fst (snd (x₉ t))) (fst (snd (snd (x₉ t))))

  step₁₁ : SameComponent T₁₁
  step₁₁ = extend step₁₀ λ t → At.unique 34 32 (1 , refl) P10 P11 R11 tt
    (Proof.Certificate.grades 32 P9 P10 P11 R10 R11 h9 h10 (holds C10.cycles))
    (fst (x₁₀ t)) (fst (snd (x₁₀ t))) (fst (snd (snd (x₁₀ t))))

  step₁₂ : SameComponent T₁₂
  step₁₂ = extend step₁₁ λ t → At.unique 33 32 (0 , refl) P11 P12 R12 tt
    (Proof.Certificate.grades 32 P10 P11 P12 R11 R12 h10 h11 (holds C11.cycles))
    (fst (x₁₁ t)) (fst (snd (x₁₁ t))) (fst (snd (snd (x₁₁ t))))
