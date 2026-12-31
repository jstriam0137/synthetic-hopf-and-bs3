{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SwitchReading where

-- If the visible and vertical paths lift together, every reading
-- of the transported comparison with its third path is preserved.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)

module On {Y A B Z V : Type} (observe : Y → A) (base : A → B) (z : Y → Z)
  (d : B) (e : Z)
  (read : (y : Y) → base (observe y) ≡ d → z y ≡ e → V)
  (y y′ : Y) (u : observe y ≡ observe y′) (v : z y ≡ z y′)
  (l : Σ[ p ∈ y ≡ y′ ] (cong observe p ≡ u) × (cong z p ≡ v)) where
  abstract
    same : (p : base (observe y) ≡ d) (p′ : base (observe y′) ≡ d) →
      PathP (λ i → base (u i) ≡ d) p p′ →
      (n : z y′ ≡ e) → read y p (v ∙ n) ≡ read y′ p′ n
    same p p′ q n i = read (fst l i) (a i) (b i)
      where
      a : PathP (λ i → base (observe (fst l i)) ≡ d) p p′
      a = subst (λ r → PathP (λ i → base (r i) ≡ d) p p′) (sym (fst (snd l))) q
      b : PathP (λ i → z (fst l i) ≡ e) (v ∙ n) n
      b = subst (λ r → PathP (λ i → r i ≡ e) (v ∙ n) n)
        (sym (snd (snd l))) (λ i → compPath-filler' v n (~ i))
