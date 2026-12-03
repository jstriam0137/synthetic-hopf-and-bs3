{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.MasterWindowArithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.BooleanReflection using (half)
open import HopfInvariantOne.SteenrodSource.PowerArithmetic using (double)

open PlusBis

left-index : ℕ → ℕ → ℕ
left-index N b = (N + N) + (N + b)

right-index : ℕ → ℕ → ℕ
right-index N a = (N + N) + a

output-degree : ℕ → ℕ → ℕ → ℕ
output-degree N a b = N + (a + b)

double-times : (n : ℕ) → double n ≡ 2 · n
double-times n = +'≡+ n n ∙ solveℕ!

twice-suc : (n : ℕ) → 2 · suc n ≡ suc (suc (2 · n))
twice-suc n = solveℕ!

half-lower : (a : ℕ) → 2 · half a ≤ a
half-lower zero = 0 , refl
half-lower (suc zero) = 1 , refl
half-lower (suc (suc a)) = subst (_≤ suc (suc a)) (sym (twice-suc (half a)))
  (suc-≤-suc (suc-≤-suc (half-lower a)))

half-upper : (a : ℕ) → a < 2 · suc (half a)
half-upper zero = 1 , refl
half-upper (suc zero) = 0 , refl
half-upper (suc (suc a)) = subst (suc (suc a) <_) (sym (twice-suc (suc (half a))))
  (suc-≤-suc (suc-≤-suc (half-upper a)))

twice-sum : (n : ℕ) → n + n ≡ 2 · n
twice-sum n = solveℕ!

half-below : (a : ℕ) → half a ≤ a
half-below a = ≤-trans (half a , twice-sum (half a)) (half-lower a)

half-column : (a j : ℕ) → j ≤ half a → 2 · j ≤ a
half-column a j p = ≤-trans (≤-·ˡ {k = 2} p) (half-lower a)

left-before-exponent : (N b j r s : ℕ)
  → r + j ≡ double N → s + double j ≡ left-index N b
  → j < N + b → r < s
left-before-exponent N b j r s pr ps below = ≤-+-cancelʳ {k = double j}
  (subst2 _<_ (sym left) (sym ps) (<-+ˡ {k = N + N} below))
  where
  left : r + double j ≡ (N + N) + j
  left = cong (r +_) (+'≡+ j j) ∙ +-assoc r j j
    ∙ cong (_+ j) (pr ∙ +'≡+ N N)

right-after-exponent : (N a j : ℕ) → N + half a < j → right-index N a < double j
right-after-exponent N a j beyond =
  subst (right-index N a <_) (sym (double-times j))
    (<≤-trans short tall)
  where
  entry : N + suc (half a) ≤ j
  entry = subst (_≤ j) (sym (+-suc N (half a))) beyond
  tall : 2 · (N + suc (half a)) ≤ 2 · j
  tall = ≤-·ˡ {k = 2} entry
  rearrange : (h : ℕ) → (N + N) + 2 · suc h ≡ 2 · (N + suc h)
  rearrange h = solveℕ!
  short : right-index N a < 2 · (N + suc (half a))
  short = subst (right-index N a <_) (rearrange (half a)) (<-+ˡ {k = N + N} (half-upper a))

left-window-bound : (N a b : ℕ) → 2 · a + b ≤ N → (N + b) + a ≤ double N
left-window-bound N a b large = subst2 _≤_ rearrange (sym (+'≡+ N N)) (≤-+ˡ {k = N} small)
  where
  small : a + b ≤ N
  small = ≤-trans (a , solveℕ!) large
  rearrange : N + (a + b) ≡ (N + b) + a
  rearrange = solveℕ!

right-window-bound : (N a b : ℕ) → 2 · a + b ≤ N → N + half a ≤ double N
right-window-bound N a b large = subst (N + half a ≤_) (sym (+'≡+ N N))
  (≤-+ˡ {k = N} (≤-trans (half-below a) (≤-trans (a + b , solveℕ!) large)))

left-column-bound : (N a b ell : ℕ) → 2 · a + b ≤ N → ell ≤ a → 2 · ell + b ≤ N
left-column-bound N a b ell large bound = ≤-trans (≤-+ʳ {k = b} (≤-·ˡ {k = 2} bound)) large

left-column-equation : (N b ell s : ℕ) → s + (2 · ell + b) ≡ N
  → s + double ((N + b) + ell) ≡ left-index N b
left-column-equation N b ell s p = cong (s +_) (+'≡+ ((N + b) + ell) ((N + b) + ell))
  ∙ rearrange ∙ cong (λ z → (N + N) + (z + b)) p
  where
  rearrange : s + (((N + b) + ell) + ((N + b) + ell))
    ≡ (N + N) + ((s + (2 · ell + b)) + b)
  rearrange = solveℕ!

left-complement : (N b ell r s : ℕ)
  → r + ((N + b) + ell) ≡ double N → s + (2 · ell + b) ≡ N
  → s + ell ≡ r
left-complement N b ell r s pr ps = inj-+m (rearrange ∙ cong (N +_) ps ∙ sym (+'≡+ N N) ∙ sym pr)
  where
  rearrange : (s + ell) + ((N + b) + ell) ≡ N + (s + (2 · ell + b))
  rearrange = solveℕ!

left-row : (N b ell r : ℕ) → r + ((N + b) + ell) ≡ double N
  → r ≡ (N ∸ b) ∸ ell
left-row N b ell r p = sym (+∸ r ell)
  ∙ cong (_∸ ell) (sym (+∸ (r + ell) b) ∙ cong (_∸ b) row)
  where
  rearrange : ((r + ell) + b) + N ≡ r + ((N + b) + ell)
  rearrange = solveℕ!
  row : (r + ell) + b ≡ N
  row = inj-+m (rearrange ∙ p ∙ +'≡+ N N)

right-column-equation : (N a ell s : ℕ) → s + (2 · ell) ≡ a
  → s + double (N + ell) ≡ right-index N a
right-column-equation N a ell s p = cong (s +_) (+'≡+ (N + ell) (N + ell))
  ∙ rearrange ∙ cong ((N + N) +_) p
  where
  rearrange : s + ((N + ell) + (N + ell)) ≡ (N + N) + (s + 2 · ell)
  rearrange = solveℕ!

right-row : (N ell r : ℕ) → r + (N + ell) ≡ double N → r ≡ N ∸ ell
right-row N ell r p = sym (+∸ r ell) ∙ cong (_∸ ell) row
  where
  rearrange : (r + ell) + N ≡ r + (N + ell)
  rearrange = solveℕ!
  row : r + ell ≡ N
  row = inj-+m (rearrange ∙ p ∙ +'≡+ N N)

module Coordinates (N a b : ℕ) (large : 2 · a + b ≤ N) where
  t-exponent : ℕ
  t-exponent = N ∸ b
  u-exponent : ℕ
  u-exponent = (N + N) ∸ a
  L : ℕ
  L = output-degree N a b

  private
    b-bound : b ≤ N
    b-bound = ≤-trans (2 · a , refl) large
    a-bound : a ≤ N + N
    a-bound = ≤-trans (≤-trans (a + b , solveℕ!) large) ≤SumLeft
    t-equation : t-exponent + b ≡ N
    t-equation = ≤-∸-+-cancel b-bound
    u-equation : u-exponent + a ≡ N + N
    u-equation = ≤-∸-+-cancel a-bound

  left-coordinate : u-exponent + L ≡ left-index N b
  left-coordinate = rearrange u-exponent ∙ cong (_+ (N + b)) u-equation
    where
    rearrange : (u : ℕ) → u + (N + (a + b)) ≡ (u + a) + (N + b)
    rearrange u = solveℕ!

  right-coordinate : t-exponent + L ≡ right-index N a
  right-coordinate = rearrange t-exponent ∙ cong (_+ (N + a)) t-equation ∙ finish
    where
    rearrange : (t : ℕ) → t + (N + (a + b)) ≡ (t + b) + (N + a)
    rearrange t = solveℕ!
    finish : N + (N + a) ≡ (N + N) + a
    finish = solveℕ!

  total-coordinate : t-exponent + (u-exponent + L) ≡ double (double N)
  total-coordinate = rearrange t-exponent u-exponent ∙ cong₂ _+_ t-equation (cong (_+ N) u-equation)
    ∙ finish ∙ sym double-four
    where
    rearrange : (t u : ℕ) → t + (u + (N + (a + b)))
      ≡ (t + b) + ((u + a) + N)
    rearrange t u = solveℕ!
    finish : N + ((N + N) + N) ≡ (N + N) + (N + N)
    finish = solveℕ!
    double-four : double (double N) ≡ (N + N) + (N + N)
    double-four = +'≡+ (double N) (double N) ∙ cong₂ _+_ (+'≡+ N N) (+'≡+ N N)
