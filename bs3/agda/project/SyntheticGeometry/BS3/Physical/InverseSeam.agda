{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.InverseSeam where

-- Transport a fully coherent seam through an equivalence.  No truncation
-- of the target graph is used to identify two-dimensional path data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)

module LiftSeam {ℓ ℓ' : Level} {Z : Type ℓ} {W : Type ℓ'} (e : Z ≃ W) where
  finish : {u v : W} {z : Z} (p : u ≡ v) (q : v ≡ e .fst z)
    → cong (invEq e) p ∙ (cong (invEq e) q ∙ retEq e z)
      ≡ cong (invEq e) (p ∙ q) ∙ retEq e z
  finish p q = assoc (cong (invEq e) p) (cong (invEq e) q) (retEq e _)
    ∙ cong (_∙ retEq e _) (sym (cong-∙ (invEq e) p q))

  extend : {u : W} {z z' : Z} (p : u ≡ e .fst z) (k : z ≡ z')
    → (cong (invEq e) p ∙ retEq e z) ∙ k
      ≡ cong (invEq e) (p ∙ cong (e .fst) k) ∙ retEq e z'
  extend p k = sym (assoc (cong (invEq e) p) (retEq e _) k)
    ∙ cong (cong (invEq e) p ∙_) (sym (Square→compPath (λ i j → retEq e (k i) j)))
    ∙ assoc (cong (invEq e) p) (cong (invEq e ∘ e .fst) k) (retEq e _)
    ∙ cong (_∙ retEq e _) (sym (cong-∙ (invEq e) p (cong (e .fst) k)))

  seam : {u v : W} {z z₀ z₁ : Z}
    (p : u ≡ v) (q : v ≡ e .fst z) (k₁ : z ≡ z₁)
    (o : u ≡ e .fst z₀) (k : z₀ ≡ z₁)
    → (p ∙ q) ∙ cong (e .fst) k₁ ≡ o ∙ cong (e .fst) k
    → (cong (invEq e) p ∙ (cong (invEq e) q ∙ retEq e z)) ∙ k₁
      ≡ (cong (invEq e) o ∙ retEq e z₀) ∙ k
  seam p q k₁ o k square = cong (_∙ k₁) (finish p q)
    ∙ extend (p ∙ q) k₁
    ∙ cong (λ t → cong (invEq e) t ∙ retEq e _) square
    ∙ sym (extend o k)
