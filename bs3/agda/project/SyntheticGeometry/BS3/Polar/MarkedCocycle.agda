{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.MarkedCocycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

private
  variable ℓ ℓ′ : Level
           A : Type ℓ
           B : Type ℓ′

uncompose-right : {x y z : A} (p : x ≡ y) (q : y ≡ z) (r : x ≡ z)
  → p ∙ q ≡ r → p ≡ r ∙ sym q
uncompose-right p q r h = rUnit p
  ∙ cong (p ∙_) (sym (rCancel q)) ∙ assoc p q (sym q)
  ∙ cong (_∙ sym q) h

module Composition (f : A → B) (a : A → A) (b : B → B)
  (d : (x : A) → f (a x) ≡ b (f x)) where

  along : {u n : A} (p : u ≡ n)
    → cong f (cong a p) ≡ (d u ∙ cong b (cong f p)) ∙ sym (d n)
  along p = uncompose-right (cong f (cong a p)) (d _) _
    (Square→compPath (λ i j → d (p i) j))

  diagram : {u v w n : A} (m : v ≡ w) (q : v ≡ a u)
    (p : u ≡ n) (r : w ≡ a n)
    → m ∙ r ≡ q ∙ cong a p
    → cong f m ∙ cong f r
      ≡ (cong f q ∙ d u) ∙ (cong b (cong f p) ∙ sym (d n))
  diagram {u} {n = n} m q p r square = sym (congFunct f m r)
    ∙ cong (cong f) square ∙ congFunct f q (cong a p)
    ∙ cong (cong f q ∙_) (along p)
    ∙ cong (cong f q ∙_) (sym (assoc (d u) (cong b (cong f p)) (sym (d n))))
    ∙ assoc (cong f q) (d u) (cong b (cong f p) ∙ sym (d n))

  padded-diagram : {u v w n : A} (m : v ≡ w) (q : v ≡ a u)
    (p : u ≡ n) (r : w ≡ a n)
    → m ∙ r ≡ q ∙ cong a p
    → cong f m ∙ (cong f r ∙ refl)
      ≡ (cong f q ∙ d u) ∙ (cong b (cong f p ∙ refl) ∙ sym (d n))
  padded-diagram {u} {n = n} m q p r square =
    cong (cong f m ∙_) (sym (rUnit (cong f r)))
    ∙ diagram m q p r square
    ∙ cong ((cong f q ∙ d u) ∙_)
      (cong (_∙ sym (d n)) (cong (cong b) (rUnit (cong f p))))

close-negative : {u v w n k : A} (a : A → A)
  (m : v ≡ w) (q : v ≡ a u) (p : u ≡ n) (r : w ≡ k) (e : a n ≡ k)
  → m ∙ r ≡ q ∙ (cong a p ∙ e)
  → m ∙ (r ∙ sym e) ≡ q ∙ cong a p
close-negative a m q p r e square = assoc m r (sym e)
  ∙ cong (_∙ sym e) square
  ∙ sym (assoc q (cong a p ∙ e) (sym e))
  ∙ cong (q ∙_)
    (sym (assoc (cong a p) e (sym e))
      ∙ cong (cong a p ∙_) (rCancel e) ∙ sym (rUnit (cong a p)))
