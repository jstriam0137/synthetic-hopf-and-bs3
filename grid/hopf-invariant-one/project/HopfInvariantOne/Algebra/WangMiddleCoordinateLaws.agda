{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangMiddleCoordinateLaws where

-- Coefficient propagation in the shared-weight kernel. Its two free
-- coordinates are the left and right paths through vertex three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Nat.Order hiding (eq)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_; Bool→Type)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.WangMiddleColumns as Col

flag : Col.Label → Col.Label → Bool
flag Col.fork Col.fork = true
flag Col.pair Col.pair = true
flag (Col.left a) (Col.left b) = b ≡ᵇ a
flag (Col.right a) (Col.right b) = b ≡ᵇ a
flag _ _ = false

private
  truth : (b : Bool) → Bool→Type b → b ≡ true
  truth false ()
  truth true h = refl

self : (l : Col.Label) → flag l l ≡ true
self Col.fork = refl
self Col.pair = refl
self (Col.left n) = truth _ (N.≡→≡ᵇ {m = n} refl)
self (Col.right n) = truth _ (N.≡→≡ᵇ {m = n} refl)

private
  iftrue : {b : Bool} → b ≡ true → Bool→Type b
  iftrue h = subst Bool→Type (sym h) tt
  impossible : {A : Type₀} → false ≡ true → A
  impossible h = Empty.rec (iftrue h)

selected : (l m : Col.Label) → flag l m ≡ true → m ≡ l
selected Col.fork Col.fork _ = refl
selected Col.pair Col.pair _ = refl
selected (Col.left a) (Col.left b) h = cong Col.left (N.≡ᵇ→≡ (iftrue h))
selected (Col.right a) (Col.right b) h = cong Col.right (N.≡ᵇ→≡ (iftrue h))
selected Col.fork Col.pair h = impossible h
selected Col.fork (Col.left b) h = impossible h
selected Col.fork (Col.right b) h = impossible h
selected Col.pair Col.fork h = impossible h
selected Col.pair (Col.left b) h = impossible h
selected Col.pair (Col.right b) h = impossible h
selected (Col.left a) Col.fork h = impossible h
selected (Col.left a) Col.pair h = impossible h
selected (Col.left a) (Col.right b) h = impossible h
selected (Col.right a) Col.fork h = impossible h
selected (Col.right a) Col.pair h = impossible h
selected (Col.right a) (Col.left b) h = impossible h

private
  pair-eq : (a b : Bool) → a ⊕ b ≡ false → a ≡ b
  pair-eq false false h = refl
  pair-eq false true h = impossible (sym h)
  pair-eq true false h = impossible (sym h)
  pair-eq true true h = refl
  last : (a b c : Bool) → a ⊕ (b ⊕ c) ≡ false → c ≡ a ⊕ b
  last false false c h = h
  last false true false h = impossible (sym h)
  last false true true h = refl
  last true false false h = impossible (sym h)
  last true false true h = refl
  last true true false h = refl
  last true true true h = impossible (sym h)

module At (r : ℕ) where
  k = 5 + r
  Valid : Col.Label → Type₀
  Valid (Col.left n) = 3 + n < k
  Valid (Col.right n) = 3 + n < k
  Valid _ = 0 < k
  record Rows (v : Col.Label → Bool) : Type₀ where
    field
      pair : v Col.fork ⊕ v Col.pair ≡ false
      triple : (n : ℕ) → 3 + n < k → v Col.fork ⊕ (v (Col.left n) ⊕ v (Col.right n)) ≡ false
      adjacent : (n : ℕ) → 4 + n < k → v (Col.left n) ⊕ v (Col.left (suc n)) ≡ false
  module Compare (x y : Col.Label → Bool) (rx : Rows x) (ry : Rows y)
    (l₀ : x (Col.left 0) ≡ y (Col.left 0)) (r₀ : x (Col.right 0) ≡ y (Col.right 0)) where
    private
      three< : 3 < k
      three< = suc-≤-suc (suc-≤-suc (suc-≤-suc zero-<suc))
      fork : x Col.fork ≡ y Col.fork
      fork = pair-eq (x Col.fork) (x (Col.left 0) ⊕ x (Col.right 0)) (Rows.triple rx 0 three<) ∙ cong₂ _⊕_ l₀ r₀ ∙ sym (pair-eq (y Col.fork) (y (Col.left 0) ⊕ y (Col.right 0)) (Rows.triple ry 0 three<))
      left : (n : ℕ) → 3 + n < k → x (Col.left n) ≡ y (Col.left n)
      left zero h = l₀
      left (suc n) h = sym (pair-eq (x (Col.left n)) (x (Col.left (suc n))) (Rows.adjacent rx n h)) ∙ left n (≤<-trans ≤-sucℕ h) ∙ pair-eq (y (Col.left n)) (y (Col.left (suc n))) (Rows.adjacent ry n h)
    agree : (l : Col.Label) → Valid l → x l ≡ y l
    agree Col.fork _ = fork
    agree Col.pair _ = sym (pair-eq (x Col.fork) (x Col.pair) (Rows.pair rx)) ∙ fork ∙ pair-eq (y Col.fork) (y Col.pair) (Rows.pair ry)
    agree (Col.left n) h = left n h
    agree (Col.right n) h = last (x Col.fork) (x (Col.left n)) (x (Col.right n)) (Rows.triple rx n h) ∙ cong₂ _⊕_ fork (left n h) ∙ sym (last (y Col.fork) (y (Col.left n)) (y (Col.right n)) (Rows.triple ry n h))
