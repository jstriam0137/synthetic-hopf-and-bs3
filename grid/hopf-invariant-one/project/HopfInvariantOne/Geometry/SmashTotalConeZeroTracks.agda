{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashTotalConeZeroTracks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inr; inl; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀-fun≡)

private
  triangle : ∀ {ℓ} {T : Type ℓ} {u v : T} (h k : u ≡ v) → h ≡ k →
    PathP (λ i → h i ≡ u) refl (sym k)
  triangle {u = u} h k p = subst (λ t → PathP (λ i → h i ≡ u) refl (sym t)) p (λ i j → h (i ∧ ~ j))

module Target {ℓ : Level} (X Y : Pointed ℓ) where
  T = X ⋀∙ Y
  pair : typ X → typ Y → typ T
  pair x y = inr (x , y)
  lx : (x : typ X) → pt T ≡ pair x (pt Y)
  lx x = push (inl x)
  ry : (y : typ Y) → pt T ≡ pair (pt X) y
  ry y = push (inr y)
  origin : lx (pt X) ≡ ry (pt Y)
  origin i j = push (push tt i) j
  across-left : {y : typ Y} (p : pt Y ≡ y) → lx (pt X) ∙ cong (pair (pt X)) p ≡ ry y
  across-left = J (λ y p → lx (pt X) ∙ cong (pair (pt X)) p ≡ ry y) (sym (rUnit _) ∙ origin)
  across-right : {x : typ X} (p : pt X ≡ x) → ry (pt Y) ∙ cong (λ z → pair z (pt Y)) p ≡ lx x
  across-right = J (λ x p → ry (pt Y) ∙ cong (λ z → pair z (pt Y)) p ≡ lx x) (sym (rUnit _) ∙ sym origin)
  module L (A : Pointed ℓ) {B : Pointed ℓ} (g : B →∙ Y) where
    private
      h = const∙ A X ⋀→∙ g
      z = const∙ (A ⋀∙ B) T
    null : h ≡ z
    null = ΣPathP (funExt (⋀-fun≡ (h .fst) (z .fst) refl (λ x → sym (ry (g .fst (x .snd))))
      (λ a → triangle _ _ (across-left (sym (g .snd))))
      (λ b → triangle _ _ (sym (rUnit (ry (g .fst b)))))) , refl)
    pure : (a : typ A) (b : typ B) → cong (λ t → t .fst (inr (a , b))) null ≡ sym (ry (g .fst b))
    pure a b = refl
  module R {A : Pointed ℓ} (B : Pointed ℓ) (f : A →∙ X) where
    private
      h = f ⋀→∙ const∙ B Y
      z = const∙ (A ⋀∙ B) T
    null : h ≡ z
    null = ΣPathP (funExt (⋀-fun≡ (h .fst) (z .fst) refl (λ x → sym (lx (f .fst (x .fst))))
      (λ a → triangle _ _ (sym (rUnit (lx (f .fst a)))))
      (λ b → triangle _ _ (across-right (sym (f .snd))))) , refl)
    pure : (a : typ A) (b : typ B) → cong (λ t → t .fst (inr (a , b))) null ≡ sym (lx (f .fst a))
    pure a b = refl
  -- The two paths start at the same pure tensor and end at the apex.
  -- The last square is the actual wedge seam in the target smash.
  left : {x : typ X} (y : typ Y) → x ≡ pt X → pair x y ≡ pt T
  left y p = cong (λ t → pair t y) p ∙ sym (ry y)
  right : (x : typ X) {y : typ Y} → y ≡ pt Y → pair x y ≡ pt T
  right x q = cong (pair x) q ∙ sym (lx x)
  corner : {x : typ X} {y : typ Y} (p : x ≡ pt X) (q : y ≡ pt Y) → left y p ≡ right x q
  corner {x} {y} p q = J (λ x p → (y : typ Y) (q : pt Y ≡ y) → left y (sym p) ≡ right x (sym q))
    (λ y q → J (λ y q → left y refl ≡ right (pt X) (sym q))
      (cong (λ t → refl ∙ sym t) (sym origin)) q) (sym p) y (sym q)
