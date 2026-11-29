{-# OPTIONS --safe --cubical #-}

-- The WHOLE product of two actual pushouts: maps, their complete mixed
-- computation, and an isomorphism with the full corner/edge/square data.
-- No product-realization equivalence or carrier lift is assumed here.
-- NOT compiler-checked in the authoring environment.
module NativePushoutProductRecursor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)

module Product
  {A B C A' B' C' Z : Type₀}
  (f : A → B) (g : A → C) (f' : A' → B') (g' : A' → C') where

  P : Type₀
  P = Pushout f g

  Q : Type₀
  Q = Pushout f' g'

  record Data : Type₀ where
    field
      ll : B → B' → Z
      lr : B → C' → Z
      rl : C → B' → Z
      rr : C → C' → Z
      vl : (b : B) (a' : A') → ll b (f' a') ≡ lr b (g' a')
      vr : (c : C) (a' : A') → rl c (f' a') ≡ rr c (g' a')
      hl : (a : A) (b' : B') → ll (f a) b' ≡ rl (g a) b'
      hr : (a : A) (c' : C') → lr (f a) c' ≡ rr (g a) c'
      mixed : (a : A) (a' : A') →
        PathP (λ i → hl a (f' a') i ≡ hr a (g' a') i)
          (vl (f a) a') (vr (g a) a')

  module Build (d : Data) where
    open Data d

    left : B → Q → Z
    left b (inl b') = ll b b'
    left b (inr c') = lr b c'
    left b (push a' j) = vl b a' j

    right : C → Q → Z
    right c (inl b') = rl c b'
    right c (inr c') = rr c c'
    right c (push a' j) = vr c a' j

    -- The inner eliminator lands in this DEPENDENT path type. Its two
    -- endpoints hold at arbitrary q, not just after inspecting q's cells.
    across : (a : A) (q : Q) → left (f a) q ≡ right (g a) q
    across a (inl b') = hl a b'
    across a (inr c') = hr a c'
    across a (push a' j) i = mixed a a' i j

    pair : P → Q → Z
    pair (inl b) q = left b q
    pair (inr c) q = right c q
    pair (push a i) q = across a q i

    push-computation : (a : A) (q : Q)
      → cong (λ p → pair p q) (push a) ≡ across a q
    push-computation a q = refl

    product-square : (a : A) (a' : A') →
      PathP (λ i → hl a (f' a') i ≡ hr a (g' a') i)
        (vl (f a) a') (vr (g a) a')
    product-square a a' i j = pair (push a i) (push a' j)

    mixed-computation : (a : A) (a' : A') → product-square a a' ≡ mixed a a'
    mixed-computation a a' = refl

  realize : Data → P → Q → Z
  realize d = Build.pair d

  extract : (P → Q → Z) → Data
  extract h = record
    { ll = λ b b' → h (inl b) (inl b')
    ; lr = λ b c' → h (inl b) (inr c')
    ; rl = λ c b' → h (inr c) (inl b')
    ; rr = λ c c' → h (inr c) (inr c')
    ; vl = λ b a' j → h (inl b) (push a' j)
    ; vr = λ c a' j → h (inr c) (push a' j)
    ; hl = λ a b' i → h (push a i) (inl b')
    ; hr = λ a c' i → h (push a i) (inr c')
    ; mixed = λ a a' i j → h (push a i) (push a' j)
    }

  extract-realize : (d : Data) → extract (realize d) ≡ d
  extract-realize d = refl

  module Retract (h : P → Q → Z) where
    private
      d = extract h
      module R = Build d

    left-return : (b : B) (q : Q) → R.left b q ≡ h (inl b) q
    left-return b (inl b') = refl
    left-return b (inr c') = refl
    left-return b (push a' j) k = h (inl b) (push a' j)

    right-return : (c : C) (q : Q) → R.right c q ≡ h (inr c) q
    right-return c (inl b') = refl
    right-return c (inr c') = refl
    right-return c (push a' j) k = h (inr c) (push a' j)

    across-return : (a : A) (q : Q) →
      PathP (λ i → R.across a q i ≡ h (push a i) q)
        (left-return (f a) q) (right-return (g a) q)
    across-return a (inl b') i k = h (push a i) (inl b')
    across-return a (inr c') i k = h (push a i) (inr c')
    across-return a (push a' j) i k = h (push a i) (push a' j)

    whole-return : (p : P) (q : Q) → realize d p q ≡ h p q
    whole-return (inl b) q = left-return b q
    whole-return (inr c) q = right-return c q
    whole-return (push a i) q k = across-return a q i k

  product-recursion-iso : Iso (P → Q → Z) Data
  Iso.fun product-recursion-iso = extract
  Iso.inv product-recursion-iso = realize
  Iso.sec product-recursion-iso = extract-realize
  Iso.ret product-recursion-iso h =
    funExt (λ p → funExt (Retract.whole-return h p))
