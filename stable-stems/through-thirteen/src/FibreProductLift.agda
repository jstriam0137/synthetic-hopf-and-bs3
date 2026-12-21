{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreProductLift where

-- A map into the homotopy fibre whose projection is null commutes
-- with every second input. Indeed it can be represented by loops,
-- and the loop space acts on the whole fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; assoc)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; ⋁↪)
open import Cubical.Homotopy.Connected
open import CellObstruction using (Null)

module Across {A B : Type₀} (f : A → B) (b : B)
    (connected : isConnected 3 (fiber f b)) (X Y : Pointed₀)
    (h : typ (X ⋁∙ₗ Y) → fiber f b) where
  private
    F = fiber f b
    L : typ X → F
    L x = h (P.inl x)
    R : typ Y → F
    R y = h (P.inr y)
    prod = ⋁↪ {A = X} {B = Y}

  Extends = T.∥ Σ[ m ∈ (typ X × typ Y → F) ] h ≡ m ∘ prod ∥₁

  private
    abstract
      glue : (m : typ X × typ Y → F)
        (l : (x : typ X) → L x ≡ m (x , pt Y))
        (r : (y : typ Y) → R y ≡ m (pt X , y)) → Extends
      glue m l r = Tr.rec T.squash₁ (λ p → T.∣ m , funExt (λ
        { (P.inl x) → l x
        ; (P.inr y) → r y
        ; (P.push tt i) → p i }) ∣₁)
        (fst (isConnectedPathP 1 {A = λ i → h (P.push tt i) ≡ m (pt X , pt Y)}
          (isConnectedPath 2 connected _ _) (l (pt X)) (r (pt Y))))

    module Vertical (a : A) (p : fst ∘ R ≡ (λ _ → a)) where
      private
        branch : A → Type₀
        branch x = f x ≡ b
        q : typ Y → branch a
        q y = subst branch (λ i → p i y) (snd (R y))
        Q : (y : typ Y) → R y ≡ (a , q y)
        Q y = ΣPathP ((λ i → p i y) , subst-filler branch (λ i → p i y) (snd (R y)))

        act : F → typ Y → F
        act (x , t) y = x , t ∙ (sym (q (pt Y)) ∙ q y)

        left : (x : typ X) → L x ≡ act (L x) (pt Y)
        left x = cong (fst (L x) ,_) (rUnit (snd (L x))
          ∙ cong (snd (L x) ∙_) (sym (lCancel (q (pt Y)))))

        right : (y : typ Y) → R y ≡ act (L (pt X)) y
        right y = Q y ∙ cong (a ,_) (lUnit (q y)
          ∙ cong (_∙ q y) (sym (rCancel (q (pt Y))))
          ∙ sym (assoc (q (pt Y)) (sym (q (pt Y))) (q y)))
          ∙ cong (λ z → act z y) (sym (cong h (P.push tt) ∙ Q (pt Y)))

      abstract
        extend : Extends
        extend = glue (λ z → act (L (fst z)) (snd z)) left right

  abstract
    extend-null : Null (fst ∘ R) → Extends
    extend-null = T.rec T.squash₁ λ { (a , p) → Vertical.extend a p }
