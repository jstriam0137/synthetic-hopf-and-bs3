{-# OPTIONS --safe --cubical --guardedness #-}
module JoinRotation where

-- For a function out of a join with values in a path space, first
-- translate its value at the origin to the identity. Its map on all
-- four-edge loops determines this normalized function.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel; rUnit; lUnit; assoc)
import MixedJoin

private
  variable X : Type₀
  variable x y : X

  constant : {A : Type₀} (f : A → X) {b : X} → ((a : A) → f a ≡ b) →
    {v : A} (r : v ≡ v) → cong f r ≡ refl
  constant f h r = subst (λ g → cong g r ≡ refl) (sym (funExt h)) refl

  change : (p : x ≡ y) → x ≡ x → y ≡ y
  change p = subst (λ a → a ≡ a) p

  change-id : (p : x ≡ y) → change p refl ≡ refl
  change-id = J (λ y p → change p refl ≡ refl) (substRefl {B = λ a → a ≡ a} refl)

  -- If two loops agree after rebasing, the loop traced by their
  -- pointwise difference is contractible.
  difference : {f g : x ≡ x} (p : f ≡ refl) (q : g ≡ refl)
    (u : f ≡ f) (v : g ≡ g) → change p u ≡ change q v →
    (λ i → u i ∙ sym (v i)) ≡ refl
  difference p q u v h =
    let l = subst-filler (λ a → a ≡ a) p u
        r = subst-filler (λ a → a ≡ a) q v
        same = constant (λ a → a ∙ sym a) rCancel (change p u)
    in transport (λ j → (λ i → l (~ j) i ∙ sym (r (~ j) i)) ≡ refl)
      (cong (λ w i → change p u i ∙ sym (w i)) (sym h) ∙ same)

module On (Q : Type₀) (u : Q) (Y : Type₀) (s : Y) where
  open MixedJoin.Loops Q u

  private
    variable n : Y

  normalize : (Space → n ≡ s) → Space → s ≡ s
  normalize f x = sym (f origin) ∙ f x

  Omega = Path (s ≡ s) refl refl

  derivative : (Space → n ≡ s) → Q → Q → Omega
  derivative f a b = change (lCancel (f origin)) (cong (normalize f) (cycle a b))

  abstract
    invariant : (f : Space → n ≡ s) {t : Y} (p : t ≡ n) →
      derivative (λ x → p ∙ f x) ≡ derivative f
    invariant f p = J (λ _ q → derivative (λ x → sym q ∙ f x) ≡ derivative f)
      (cong derivative (funExt λ x → sym (lUnit (f x)))) (sym p)

    recover : (f g : Space → n ≡ s) → derivative f ≡ derivative g →
      (x : Space) → normalize f x ≡ normalize g x
    recover f g h x =
      let k = λ z → normalize f z ∙ sym (normalize g z)
          close = λ a b → difference (lCancel (f origin)) (lCancel (g origin))
              (cong (normalize f) (cycle a b)) (cong (normalize g) (cycle a b)) (λ i → h i a b)
          at-origin = cong₂ _∙_ (lCancel (f origin)) (cong sym (lCancel (g origin))) ∙ sym (rUnit refl)
      in MixedJoin.cancel _ _ (sym (For.contract _ k close x) ∙ at-origin)

  module Product (n : Y) (f : Space → n ≡ s) (m : Space → Space → Space)
    (left : (y : Space) → m origin y ≡ y)
    (right : (x : Space) → m x origin ≡ x) where

    Action = (x y : Space) → (f y ∙ sym (f origin)) ∙ f x ≡ f (m x y)
    rotate : Q → Q → Space → Omega
    rotate a b y = derivative (λ x → f (m x y)) a b

    mixed : (a b : Q) → Q → Q → rotate a b origin ≡ rotate a b origin
    mixed a b c d = cong (rotate a b) (cycle c d)

    Test = (a b c d : Q) → mixed a b c d ≡ refl

    private
      fixed : (a b : Q) → rotate a b origin ≡ derivative f a b
      fixed a b = cong (λ g → derivative g a b) (funExt λ z → cong f (right z))

      edge-zero : (a b : Q) → cycle a b ≡ refl → (y : Space) → rotate a b y ≡ refl
      edge-zero a b p y = let g = λ z → f (m z y)
                              e = lCancel (g origin)
                          in cong (λ w → change e (cong (normalize g) w)) p ∙ change-id e

    abstract
      first-axis : (b c d : Q) → mixed u b c d ≡ refl
      first-axis b c d = constant (rotate u b) (edge-zero u b (first b)) (cycle c d)

      second-axis : (a c d : Q) → mixed a u c d ≡ refl
      second-axis a c d = constant (rotate a u) (edge-zero a u (second a)) (cycle c d)

      third-axis : (a b d : Q) → mixed a b u d ≡ refl
      third-axis a b d = cong (cong (rotate a b)) (first d)

      fourth-axis : (a b c : Q) → mixed a b c u ≡ refl
      fourth-axis a b c = cong (cong (rotate a b)) (second c)

      reduce : Action → Test
      reduce h a b c d = constant (rotate a b)
        (λ y → cong (λ g → derivative g a b) (sym (funExt λ z → h z y))
          ∙ (λ i → invariant f (f y ∙ sym (f origin)) i a b)) (cycle c d)

      restore : Test → Action
      restore t x y = let g = λ z → f (m z y)
                          eq : derivative f ≡ derivative g
                          eq = funExt λ a → funExt λ b → sym (fixed a b)
                            ∙ For.contract Omega (rotate a b) (t a b) y
                      in sym (assoc (f y) (sym (f origin)) (f x))
                        ∙ cong₂ _∙_ (sym (cong f (left y))) (recover f g eq x)
                        ∙ assoc (g origin) (sym (g origin)) (g x)
                        ∙ cong (_∙ g x) (rCancel (g origin)) ∙ sym (lUnit (g x))
