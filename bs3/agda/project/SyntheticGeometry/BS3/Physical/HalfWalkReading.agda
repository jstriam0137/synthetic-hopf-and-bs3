{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.HalfWalkReading where

-- Endpoint transport for a full, retained signed halfwalk.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)

private
  variable ℓ ℓ' : Level

cancel-end : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → (p ∙ q) ∙ sym q ≡ p
cancel-end p q = sym (assoc p q (sym q)) ∙ cong (p ∙_) (rCancel q) ∙ sym (rUnit p)

rejoin : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : z ≡ y)
  → (p ∙ sym q) ∙ q ≡ p
rejoin p q = cancel-end p (sym q)

cancel-two : {X : Type ℓ} {x y z w : X} (p : x ≡ y) (r : z ≡ y) (t : w ≡ z)
  → ((p ∙ sym r) ∙ sym t) ∙ (t ∙ r) ≡ p
cancel-two p r t = assoc ((p ∙ sym r) ∙ sym t) t r
  ∙ cong (_∙ r) (rejoin (p ∙ sym r) t) ∙ rejoin p r

-- Read a path after both of its geometric endpoints have been calibrated.
normalized-reading : {X : Type ℓ} {Y : Type ℓ'} {Z : Type ℓ'}
  (f : X → Z) (c : X → Y) (read : Y → Z)
  (h : (x : X) → f x ≡ read (c x)) {x y : X} {n s : Y}
  (p : x ≡ y) (en : c x ≡ n) (es : c y ≡ s)
  (fn : f x ≡ read n) (fs : f y ≡ read s)
  → h x ∙ cong read en ≡ fn → h y ∙ cong read es ≡ fs
  → cong read ((sym en ∙ cong c p) ∙ es)
    ≡ (sym fn ∙ cong f p) ∙ fs
normalized-reading f c read h {x} {y} p en es fn fs hn hs =
  cong-∙ read (sym en ∙ cong c p) es
  ∙ cong (_∙ cong read es) (cong-∙ read (sym en) (cong c p))
  ∙ cong (_∙ cong read es)
    (cong (_∙ cong (λ z → read (c z)) p)
      (lUnit (sym (cong read en))
        ∙ cong (_∙ sym (cong read en)) (sym (lCancel fn))
        ∙ sym (assoc (sym fn) fn (sym (cong read en)))
        ∙ cong (sym fn ∙_) (sym (cong (_∙ sym (cong read en)) hn)
          ∙ cancel-end (h x) (cong read en)))
      ∙ sym (assoc (sym fn) (h x) (cong (λ z → read (c z)) p))
      ∙ cong (sym fn ∙_) (sym (Square→compPath (λ i j → h (p i) j)))
      ∙ assoc (sym fn) (cong f p) (h y))
  ∙ sym (assoc (sym fn ∙ cong f p) (h y) (cong read es))
  ∙ cong ((sym fn ∙ cong f p) ∙_) hs

cancel-telescope : {X : Type ℓ} {x y z w v : X}
  (p : x ≡ y) (q : y ≡ z) (r : w ≡ z) (t : v ≡ w)
  → (((p ∙ q) ∙ sym r) ∙ sym t) ∙ ((t ∙ r) ∙ sym q) ≡ p
cancel-telescope p q r t =
  assoc (((p ∙ q) ∙ sym r) ∙ sym t) (t ∙ r) (sym q)
  ∙ cong (_∙ sym q)
    (assoc (((p ∙ q) ∙ sym r) ∙ sym t) t r
      ∙ cong (_∙ r) (rejoin ((p ∙ q) ∙ sym r) t)
      ∙ rejoin (p ∙ q) r)
  ∙ cancel-end p q

endpoint-half : {X : Type ℓ} (a : X → X) (arc : (x : X) → x ≡ a x)
  {j₀ j₁ k₀ k₁ : X} (h₀ : j₀ ≡ k₀) (h₁ : j₁ ≡ k₁) (b : a k₀ ≡ k₁)
  → arc j₀ ∙ ((cong a h₀ ∙ b) ∙ sym h₁) ≡ (h₀ ∙ (arc k₀ ∙ b)) ∙ sym h₁
endpoint-half a arc {j₀} {j₁} {k₀} {k₁} h₀ h₁ b =
  assoc (arc j₀) (cong a h₀ ∙ b) (sym h₁)
  ∙ cong (_∙ sym h₁)
    (assoc (arc j₀) (cong a h₀) b
      ∙ cong (_∙ b) (sym (Square→compPath (λ i t → arc (h₀ i) t)))
      ∙ sym (assoc h₀ (arc k₀) b))

module Inverse {X Y : Type ℓ} (e : X ≃ Y) where
  point : {x : X} {y : Y} → e .fst x ≡ y → x ≡ invEq e y
  point {x} p = sym (retEq e x) ∙ cong (invEq e) p
  reading : {x x′ : X} {y y′ : Y} (p : x ≡ x′) (n : e .fst x ≡ y) (s : e .fst x′ ≡ y′)
    → cong (invEq e) ((sym n ∙ cong (e .fst) p) ∙ s) ≡ (sym (point n) ∙ p) ∙ point s
  reading p n s = normalized-reading (λ z → z) (e .fst) (invEq e) (λ x → sym (retEq e x))
    p n s (point n) (point s) refl refl

module Move {J : Type ℓ} {X : Type ℓ'} (a : X → X)
  {j k : J → X} (h : (z : J) → j z ≡ k z) {north south : J}
  (b : a (k north) ≡ k south) where
  south-path : a (j north) ≡ j south
  south-path = (cong a (h north) ∙ b) ∙ sym (h south)

  halves : (arc : (y : X) → y ≡ a y) (p : north ≡ south)
    → arc (k north) ∙ b ≡ cong k p
    → arc (j north) ∙ south-path ≡ cong j p
  halves arc p v = assoc (arc (j north)) (cong a (h north) ∙ b) (sym (h south))
    ∙ cong (_∙ sym (h south))
      (assoc (arc (j north)) (cong a (h north)) b
        ∙ cong (_∙ b) (sym (Square→compPath (λ i t → arc (h north i) t)))
        ∙ sym (assoc (h north) (arc (k north)) b)
        ∙ cong (h north ∙_) v
        ∙ sym (Square→compPath (λ i t → h (p i) t)))
    ∙ cancel-end (cong j p) (h south)
