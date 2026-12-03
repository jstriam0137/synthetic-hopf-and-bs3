{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.JoinAxisAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

private variable ℓ : Level

homotopy-edge : {X Y : Type ℓ} {f g : X → Y} (h : (x : X) → f x ≡ g x)
  {x y : X} (p : x ≡ y)
  → h y ≡ (sym (cong f p) ∙∙ h x ∙∙ cong g p)
homotopy-edge {f = f} {g = g} h {x} {y} p = cong fst
  (compPath-unique (sym (cong f p)) (h x) (cong g p)
    (h y , λ j i → h (p j) i)
    (_ , doubleCompPath-filler (sym (cong f p)) (h x) (cong g p)))

base-triangle : {Z : Type ℓ} {a b z : Z} (edge : a ≡ b) {p : a ≡ z} {q : b ≡ z}
  → PathP (λ i → edge i ≡ z) p q → edge ≡ p ∙ sym q
base-triangle {z = z} edge {p} {q} h = cong fst
  (compPath-unique p refl (sym q)
    (edge , λ j i → h i (~ j)) (_ , doubleCompPath-filler p refl (sym q)))
  ∙ doubleCompPath-elim' p refl (sym q) ∙ cong (p ∙_) (sym (lUnit (sym q)))

extend-axis : {X Z : Type ℓ} (f : X → Z) {z : Z} (a : (x : X) → z ≡ f x)
  {x y : X} (p : x ≡ y) → a x ∙ cong f p ≡ a y
extend-axis f a {x} p = J (λ y p → a x ∙ cong f p ≡ a y) (sym (rUnit (a x))) p

reverse-extension : {Z : Type ℓ} {z x y : Z} (a : z ≡ x) (p : x ≡ y) (b : z ≡ y)
  → a ∙ p ≡ b → p ∙ sym b ≡ sym a
reverse-extension a p b h = cong (λ t → p ∙ sym t) (sym h)
  ∙ cong (p ∙_) (symDistr a p) ∙ assoc p (sym p) (sym a)
  ∙ cong (_∙ sym a) (rCancel p) ∙ sym (lUnit (sym a))

axis-edge-normal : {Z : Type ℓ} {lb rb lm rm l r z : Z}
  (c : lb ≡ rb) (lp : lb ≡ z) (rp : rb ≡ z) (c-id : c ≡ lp ∙ sym rp)
  (a : lb ≡ lm) (b : rb ≡ rm) (left : l ≡ lm) (right : rm ≡ r)
  (l₀ : lb ≡ l) (r₀ : rb ≡ r) → l₀ ∙ left ≡ a → b ∙ right ≡ r₀
  → ((left ∙ (sym a ∙∙ c ∙∙ b)) ∙ right) ≡ (sym l₀ ∙ lp) ∙ sym (sym r₀ ∙ rp)
axis-edge-normal c lp rp cid a b left right l₀ r₀ lhs rhs =
  cong (λ t → (left ∙ t) ∙ right) (doubleCompPath-elim' (sym a) c b)
  ∙ cong (_∙ right) (assoc left (sym a) (c ∙ b))
  ∙ sym (assoc (left ∙ sym a) (c ∙ b) right)
  ∙ cong ((left ∙ sym a) ∙_) (sym (assoc c b right))
  ∙ cong₂ _∙_ (reverse-extension l₀ left a lhs) (cong₂ _∙_ cid rhs)
  ∙ cong (sym l₀ ∙_) (sym (assoc lp (sym rp) r₀))
  ∙ assoc (sym l₀) lp (sym rp ∙ r₀)
  ∙ cong ((sym l₀ ∙ lp) ∙_) (sym (symDistr (sym r₀) rp))

-- The same trace along the two arms, now closed at the common base.
arm-loop-normal : {Z : Type ℓ} {lm rm l r lb rb z : Z}
  (p : lm ≡ l) (c : lm ≡ rm) (q : rm ≡ r)
  (a : l ≡ lb) (b : r ≡ rb) (lp : lb ≡ z) (rp : rb ≡ z)
  → (sym (a ∙ lp) ∙∙ ((sym p ∙ c) ∙ q) ∙∙ (b ∙ rp))
    ≡ sym ((p ∙ a) ∙ lp) ∙ c ∙ (q ∙ b) ∙ rp
arm-loop-normal p c q a b lp rp =
  doubleCompPath-elim' (sym (a ∙ lp)) ((sym p ∙ c) ∙ q) (b ∙ rp)
  ∙ cong (sym (a ∙ lp) ∙_) (sym (assoc (sym p ∙ c) q (b ∙ rp)))
  ∙ cong (sym (a ∙ lp) ∙_) (sym (assoc (sym p) c (q ∙ b ∙ rp)))
  ∙ assoc (sym (a ∙ lp)) (sym p) (c ∙ q ∙ b ∙ rp)
  ∙ cong₂ _∙_ (sym (symDistr p (a ∙ lp)) ∙ cong sym (assoc p a lp))
      (cong (c ∙_) (assoc q b rp))
