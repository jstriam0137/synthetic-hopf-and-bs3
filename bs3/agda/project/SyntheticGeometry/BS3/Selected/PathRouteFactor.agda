{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PathRouteFactor where

-- Route factoring on abstract paths, instantiated only after its
-- reassociation proof is checked.  This avoids repeatedly unfolding the
-- concrete carrier normalizers during their higher comparisons.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

private variable ℓ : Level

normalize : {A : Type ℓ} {a b c d e : A}
  (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (n : a ≡ d) (t : d ≡ e)
  → n ≡ p ∙ q ∙ r → n ∙ t ≡ p ∙ q ∙ (r ∙ t)
normalize p q r n t h = cong (_∙ t) h
  ∙ sym (assoc p (q ∙ r) t)
  ∙ cong (p ∙_) (sym (assoc q r t))

finish : {A : Type ℓ} {a b c d e : A}
  (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (t : d ≡ e)
  (rt : c ≡ e) (whole : a ≡ e) (route : a ≡ d)
  → whole ≡ p ∙ q ∙ rt → rt ≡ r ∙ t → p ∙ (q ∙ r) ≡ route
  → whole ≡ route ∙ t
finish p q r t rt whole route h k l = h
  ∙ cong (λ s → p ∙ q ∙ s) k
  ∙ cong (p ∙_) (assoc q r t)
  ∙ assoc p (q ∙ r) t
  ∙ cong (_∙ t) l
