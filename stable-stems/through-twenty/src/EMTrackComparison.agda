{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackComparison where

-- Compare the two ends of a zigzag after a change of intermediate
-- endpoints. This keeps the chosen paths, including their order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)

open import Cubical.Algebra.AbGroup.Base
import EMTrackClass

module Over (G : AbGroup ℓ-zero) (k : ℕ) where
  private module D = EMTrackClass.At G k using (B; n; δ)
  open D using (B)
  abstract
    move : {x y z : B} (p : x ≡ y) (q : y ≡ z) (r : x ≡ z) →
      D.δ (p ∙ q) r ≡ D.δ q (sym p ∙ r)
    move {x} {y} {z} p = J (λ u a → (q : u ≡ z) (r : x ≡ z) →
      D.δ (a ∙ q) r ≡ D.δ q (sym a ∙ r))
      (λ q r → cong₂ D.δ (sym (lUnit q)) (lUnit r)) p

  module Along {X : Type} (f : X → B) where
    extend : {x y : X} {z : B} → x ≡ y → f y ≡ z → f x ≡ z
    extend p h = cong f p ∙ h
    abstract
      unfold : {x y w : X} {z : B} (p : x ≡ y) (q : y ≡ w) (h : f w ≡ z) →
        extend p (extend q h) ≡ extend (p ∙ q) h
      unfold p q h = assoc _ _ _ ∙ cong (_∙ h) (sym (cong-∙ f p q))

      step : {x y w : X} {z : B} (p : x ≡ y) (q : x ≡ w) (h : f y ≡ z) (l : f w ≡ z) →
        D.δ (extend p h) (extend q l) ≡ D.δ h (extend (sym p ∙ q) l)
      step p q h l = move (cong f p) h (extend q l)
        ∙ cong (D.δ h) (unfold (sym p) q l)
