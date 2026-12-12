{-# OPTIONS --safe --cubical #-}
-- Dimension-uniform finite-matrix norm theorem.  No polynomial expansion.
module Hopf.Algebra.InstanceMatrixGramNorm where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData using (Fin; FinVec; zero)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.BigOps
open import Cubical.Algebra.Matrix using (FinMatrix; mulFinMatrix; mulFinMatrixAssoc)

module GramNorm {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  private
    ring = CommRing→Ring R
    variable m n k : ℕ
  open Sum ring
  open KroneckerDelta ring

  Mat : ℕ → ℕ → Type ℓ
  Mat m n = FinMatrix (fst R) m n

  _⋆_ : Mat m n → Mat n k → Mat m k
  _⋆_ = mulFinMatrix ring
  infixl 8 _⋆_

  transpose : Mat m n → Mat n m
  transpose M i j = M j i

  row : FinVec (fst R) n → Mat 1 n
  row v _ j = v j

  col : FinVec (fst R) n → Mat n 1
  col v i _ = v i

  action : Mat m n → FinVec (fst R) n → FinVec (fst R) m
  action M v i = ∑ (λ j → M i j · v j)

  quadratic : FinVec (fst R) n → fst R
  quadratic v = ∑ (λ i → v i · v i)

  scalar-identity : (q : fst R) → Mat n n
  scalar-identity q i j = q · δ i j

  scale : (q : fst R) → Mat m n → Mat m n
  scale q M i j = q · M i j

  row-action : (M : Mat m n) (v : FinVec (fst R) n) →
    row (action M v) ≡ row v ⋆ transpose M
  row-action M v = funExt (λ _ → funExt (λ j → ∑Ext (λ a → ·Comm (M j a) (v a))))

  scalar-identity-action : (q : fst R) (M : Mat n k) →
    scalar-identity q ⋆ M ≡ scale q M
  scalar-identity-action {n = n} q M = funExt λ i → funExt λ j →
    ∑Ext (λ a → sym (·Assoc q (δ i a) (M a j))) ∙
    sym (∑Mulrdist q (λ a → δ i a · M a j)) ∙
    cong (q ·_) (∑Mul1r n (λ a → M a j) i)

  move-scalar : (q a : fst R) → a · (q · a) ≡ q · (a · a)
  move-scalar q a = ·Assoc a q a ∙ cong (_· a) (·Comm a q) ∙ sym (·Assoc q a a)

  gram-norm : (M : Mat m n) (q : fst R) →
    transpose M ⋆ M ≡ scalar-identity q →
    (v : FinVec (fst R) n) → quadratic (action M v) ≡ q · quadratic v
  gram-norm M q gram v =
    quadratic (action M v)
      ≡⟨ cong (λ U → (U ⋆ col (action M v)) zero zero) (row-action M v) ⟩
    ((row v ⋆ transpose M) ⋆ (M ⋆ col v)) zero zero
      ≡⟨ cong (λ U → U zero zero) (sym (mulFinMatrixAssoc ring (row v) (transpose M) (M ⋆ col v))) ⟩
    (row v ⋆ (transpose M ⋆ (M ⋆ col v))) zero zero
      ≡⟨ cong (λ U → (row v ⋆ U) zero zero) (mulFinMatrixAssoc ring (transpose M) M (col v)) ⟩
    (row v ⋆ ((transpose M ⋆ M) ⋆ col v)) zero zero
      ≡⟨ cong (λ U → (row v ⋆ (U ⋆ col v)) zero zero) gram ⟩
    (row v ⋆ (scalar-identity q ⋆ col v)) zero zero
      ≡⟨ cong (λ U → (row v ⋆ U) zero zero) (scalar-identity-action q (col v)) ⟩
    (row v ⋆ scale q (col v)) zero zero
      ≡⟨ ∑Ext (λ a → move-scalar q (v a)) ⟩
    ∑ (λ a → q · (v a · v a))
      ≡⟨ sym (∑Mulrdist q (λ a → v a · v a)) ⟩
    q · quadratic v ∎
