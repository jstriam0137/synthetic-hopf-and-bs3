{-# OPTIONS --safe --cubical --guardedness #-}
module MixedJoin where

-- A join has a preferred spanning tree once a vertex on either side
-- has been named. Evaluate a map on the remaining four-edge loops.
open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; rCancel; rUnit; lUnit; assoc)
open import Cubical.Foundations.Transport using (subst⁻Subst)
import Cubical.HITs.Join as Jn

private
  variable X Y : Type₀
  variable x y z : X

  fill : (p : x ≡ y) (q : y ≡ z) {r : x ≡ z} →
    p ∙ q ≡ r → PathP (λ i → x ≡ q i) p r
  fill {x = x} p = J (λ z q → {r : x ≡ z} → p ∙ q ≡ r → PathP (λ i → x ≡ q i) p r)
    (λ h → rUnit p ∙ h)

  reb : (p : x ≡ y) → x ≡ x → y ≡ y
  reb p = subst (λ u → u ≡ u) p

  zero : (p : x ≡ y) → reb p refl ≡ refl
  zero = J (λ y p → reb p refl ≡ refl) (substRefl {B = λ u → u ≡ u} refl)

  reflect : (p : x ≡ y) (r : x ≡ x) → reb p r ≡ refl → r ≡ refl
  reflect p r h = sym (subst⁻Subst (λ u → u ≡ u) p r)
    ∙ cong (reb (sym p)) h ∙ zero (sym p)

  constant : (f : X → Y) {b : Y} → ((a : X) → f a ≡ b) → (r : x ≡ x) → cong f r ≡ refl
  constant f h r = subst (λ g → cong g r ≡ refl) (sym (funExt h)) refl

cancel : (p q : x ≡ y) → p ∙ sym q ≡ refl → p ≡ q
cancel p q h = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc p (sym q) q
  ∙ cong (_∙ q) h ∙ sym (lUnit q)

module Loops (Q : Type₀) (u : Q) where
  Space = Jn.join Q Q
  origin : Space
  origin = Jn.inl u

  private
    l : (a : Q) → origin ≡ Jn.inl a
    l a = Jn.push u u ∙ sym (Jn.push a u)
    r : (b : Q) → origin ≡ Jn.inr b
    r b = Jn.push u b

  cycle : Q → Q → origin ≡ origin
  cycle a b = (l a ∙ Jn.push a b) ∙ sym (r b)

  abstract
    first : (b : Q) → cycle u b ≡ refl
    first b = cong (_∙ sym (r b)) (cong (_∙ r b) (rCancel (r u)) ∙ sym (lUnit (r b)))
      ∙ rCancel (r b)

    second : (a : Q) → cycle a u ≡ refl
    second a = cong (_∙ sym (r u)) (sym (assoc (r u) (sym (Jn.push a u)) (Jn.push a u))
      ∙ cong (r u ∙_) (lCancel (Jn.push a u)) ∙ sym (rUnit (r u))) ∙ rCancel (r u)

  module For (Y : Type₀) (f : Space → Y) where
    private
      edge : (a b : Q) → cong f (cycle a b) ≡ refl →
        cong f (l a) ∙ cong f (Jn.push a b) ≡ cong f (r b)
      edge a b h = sym (cong-∙ f (l a) (Jn.push a b)) ∙ cancel _ (cong f (r b))
        (sym (cong-∙ f (l a ∙ Jn.push a b) (sym (r b))) ∙ h)

    contract : ((a b : Q) → cong f (cycle a b) ≡ refl) → (x : Space) → f origin ≡ f x
    contract h (Jn.inl a) = cong f (l a)
    contract h (Jn.inr b) = cong f (r b)
    contract h (Jn.push a b i) = fill (cong f (l a)) (cong f (Jn.push a b)) (edge a b (h a b)) i

module On (Q : Type₀) (u : Q) (Y : Type₀)
  (F : Jn.join Q Q → Jn.join Q Q → Y)
  (left : (x : Jn.join Q Q) → F (Jn.inl u) x ≡ F (Jn.inl u) (Jn.inl u))
  (right : (x : Jn.join Q Q) → F x (Jn.inl u) ≡ F (Jn.inl u) (Jn.inl u)) where
  open Loops Q u
  base = F origin origin

  row : Q → Q → Space → base ≡ base
  row a b y = reb (left y) (cong (λ x → F x y) (cycle a b))

  private
    fixed : (a b : Q) → row a b origin ≡ refl
    fixed a b = cong (reb (left origin)) (constant (λ x → F x origin) right (cycle a b))
      ∙ zero (left origin)

  mixed : Q → Q → Q → Q → Path (base ≡ base) refl refl
  mixed a b c d = reb (fixed a b) (cong (row a b) (cycle c d))

  Test = (a b c d : Q) → mixed a b c d ≡ refl
  Null = (x y : Space) → F x y ≡ base

  private
    first-pair : (a b c d : Q) → cycle a b ≡ refl → mixed a b c d ≡ refl
    first-pair a b c d h = cong (reb (fixed a b)) (constant (row a b)
      (λ y → cong (λ p → reb (left y) (cong (λ x → F x y) p)) h ∙ zero (left y))
      (cycle c d)) ∙ zero (fixed a b)

    second-pair : (a b c d : Q) → cycle c d ≡ refl → mixed a b c d ≡ refl
    second-pair a b c d h = cong (λ p → reb (fixed a b) (cong (row a b) p)) h
      ∙ zero (fixed a b)

  abstract
    first-axis : (b c d : Q) → mixed u b c d ≡ refl
    first-axis b c d = first-pair u b c d (first b)

    second-axis : (a c d : Q) → mixed a u c d ≡ refl
    second-axis a c d = first-pair a u c d (second a)

    third-axis : (a b d : Q) → mixed a b u d ≡ refl
    third-axis a b d = second-pair a b u d (first d)

    fourth-axis : (a b c : Q) → mixed a b c u ≡ refl
    fourth-axis a b c = second-pair a b c u (second c)

    reduce : Null → Test
    reduce h a b c d = cong (reb (fixed a b)) (constant (row a b)
      (λ y → cong (reb (left y)) (constant (λ x → F x y) (λ x → h x y) (cycle a b))
        ∙ zero (left y)) (cycle c d)) ∙ zero (fixed a b)

    restore : Test → Null
    restore t x y = sym (For.contract Y (λ z → F z y) (λ a b →
      reflect (left y) _ (sym (For.contract (base ≡ base) (row a b)
        (λ c d → reflect (fixed a b) _ (t a b c d)) y) ∙ fixed a b)) x) ∙ left y
