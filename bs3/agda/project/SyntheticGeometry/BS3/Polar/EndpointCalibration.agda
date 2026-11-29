{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.EndpointCalibration where

-- Whole endpoint squares under calibration of their marked paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Physical.HalfWalkReading as Reading

private
  variable ℓ : Level
           X : Type ℓ

paste : {x y z a b c : X} (m : x ≡ y) (n : y ≡ z)
  (p : y ≡ b) (q : z ≡ c) (r : x ≡ a) (d : a ≡ b) (e : b ≡ c)
  → m ∙ p ≡ r ∙ d → n ∙ q ≡ p ∙ e
  → (m ∙ n) ∙ q ≡ r ∙ (d ∙ e)
paste m n p q r d e h k = sym (assoc m n q)
  ∙ cong (m ∙_) k ∙ assoc m p e ∙ cong (_∙ e) h ∙ sym (assoc r d e)

move-square : (a : X → X) {j₀ j₁ k₀ k₁ z₀ z₁ : X}
  (b₀ : j₀ ≡ k₀) (b₁ : j₁ ≡ k₁) (t₀ : k₀ ≡ z₀) (t₁ : k₁ ≡ z₁)
  (c : a k₀ ≡ k₁) (d : a z₀ ≡ z₁)
  (n₀ : j₀ ≡ z₀) (n₁ : j₁ ≡ z₁)
  → b₀ ∙ t₀ ≡ n₀ → b₁ ∙ t₁ ≡ n₁ → c ∙ t₁ ≡ cong a t₀ ∙ d
  → cong a n₀ ∙ d ≡ ((cong a b₀ ∙ c) ∙ sym b₁) ∙ n₁
move-square a b₀ b₁ t₀ t₁ c d n₀ n₁ h₀ h₁ square = sym
  (cong (((cong a b₀ ∙ c) ∙ sym b₁) ∙_) (sym h₁)
    ∙ assoc ((cong a b₀ ∙ c) ∙ sym b₁) b₁ t₁
    ∙ cong (_∙ t₁) (Reading.rejoin (cong a b₀ ∙ c) b₁)
    ∙ sym (assoc (cong a b₀) c t₁)
    ∙ cong (cong a b₀ ∙_) square
    ∙ assoc (cong a b₀) (cong a t₀) d
    ∙ cong (_∙ d) (sym (congFunct a b₀ t₀))
    ∙ cong (λ p → cong a p ∙ d) h₀)

rebase-square : (a : X → X) {u v w x y x′ y′ : X}
  (m : v ≡ w) (q : v ≡ a u) (p : u ≡ x) (r : w ≡ y) (e : a x ≡ y)
  (k₀ : x′ ≡ x) (k₁ : y′ ≡ y) (e′ : a x′ ≡ y′)
  → m ∙ r ≡ q ∙ (cong a p ∙ e)
  → cong a k₀ ∙ e ≡ e′ ∙ k₁
  → m ∙ (r ∙ sym k₁) ≡ q ∙ (cong a (p ∙ sym k₀) ∙ e′)
rebase-square a m q p r e k₀ k₁ e′ square ends =
  assoc m r (sym k₁) ∙ cong (_∙ sym k₁) square
  ∙ sym (assoc q (cong a p ∙ e) (sym k₁))
  ∙ cong (q ∙_) (sym (assoc (cong a p) e (sym k₁))
    ∙ cong (cong a p ∙_) (Square→compPath (λ i j → compPath→Square ends (~ j) i))
    ∙ assoc (cong a p) (cong a (sym k₀)) e′
    ∙ cong (_∙ e′) (sym (congFunct a p (sym k₀))))
