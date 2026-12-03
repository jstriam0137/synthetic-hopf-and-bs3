{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.EdgeEndpointCharges where

-- Each term in the independently constructed May cut matrix preserves
-- endpoint-minus-start potential for every function on the vertices.
-- A word with all ends colored one and all starts zero is separated
-- from every shorter source: its full endpoint charge exceeds the
-- number of edges in that source.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-reflexive; ≤-trans; ≤-+-≤; ≤SumLeft; <-irrefl)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_; map; _++_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as C
import HopfInvariantOne.Algebra.AtomicEdgeGradings as G
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as E

private
  shuffle : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d = solveℕ!
  edge-sum : (a b c : ℕ) → (a + (b + 0)) + (c + 0) ≡ (a + 0) + (b + (c + 0))
  edge-sum a b c = solveℕ!
  preserved-end : (j t i : ℕ) → E.end (j , t + suc i) ≡ E.end (suc j + i , t)
  preserved-end j t i = solveℕ!

module Potential (f : ℕ → ℕ) where
  ends starts : (n : ℕ) → T.Word n → ℕ
  ends n = S.sumWord n (λ c → f (E.end c))
  starts n = S.sumWord n (λ c → f (E.start c))
  Balance : (n : ℕ) → T.Word n → (m : ℕ) → T.Word m → Type₀
  Balance n x m y = ends m y + starts n x ≡ ends n x + starts m y

  join : (n m q r : ℕ) (x : T.Word n) (y : T.Word m) (z : T.Word q) (s : T.Word r)
    → Balance n x m y → Balance q z r s → Balance (n + q) (T.append n q x z) (m + r) (T.append m r y s)
  join n m q r x y z s l h = cong₂ _+_ (S.sum-append m r (λ a → f (E.end a)) y s) (S.sum-append n q (λ a → f (E.start a)) x z)
    ∙ shuffle (ends m y) (ends r s) (starts n x) (starts q z) ∙ cong₂ _+_ l h
    ∙ shuffle (ends n x) (starts m y) (ends q z) (starts r s)
    ∙ sym (cong₂ _+_ (S.sum-append n q (λ a → f (E.end a)) x z) (S.sum-append m r (λ a → f (E.start a)) y s))

  private
    edge : (j i t : ℕ) → G.Each (Balance 1 ((j + i , t) , tt) 2) (C.edge j i t)
    edge zero i t = G.nil
    edge (suc j) i t = G.cons (cong (λ a → (a + (f (E.end (i , t)) + 0)) + (f t + 0)) (cong f (preserved-end j t i))
        ∙ cong (λ b → (f (E.end (suc j + i , t)) + (b + 0)) + (f t + 0)) (cong f (N.+-comm (suc i) t))
        ∙ edge-sum (f (E.end (suc j + i , t))) (f (t + suc i)) (f t))
      (subst (λ h → G.Each (Balance 1 ((h , t) , tt) 2) (C.edge j (suc i) t))
        (N.+-suc j i) (edge j (suc i) t))

  cuts : (n : ℕ) (x : T.Word n) → G.Each (Balance n x (suc n)) (C.cuts n x)
  cuts zero tt = G.nil
  cuts (suc n) ((j , t) , tail) = G.each-append
    (G.each-map {P = Balance 1 ((j + 0 , t) , tt) 2}
      {Q = Balance (suc n) ((j , t) , tail) (suc (suc n))}
      (λ z → T.append 2 n z tail)
      (λ z eq → join 1 2 n n ((j , t) , tt) z tail tail
        (subst (λ h → Balance 1 ((h , t) , tt) 2 z) (N.+-zero j) eq) refl) (edge j 0 t))
    (G.each-map {P = Balance n tail (suc n)} {Q = Balance (suc n) ((j , t) , tail) (suc (suc n))}
      ((j , t) ,_) (λ z eq → join 1 1 n (suc n) ((j , t) , tt) ((j , t) , tt) tail z refl eq) (cuts n tail))

  Saturated : (n : ℕ) → T.Word n → Type₀
  Saturated n w = (ends n w ≡ n) × (starts n w ≡ 0)

  module Bounded (bound : (i : ℕ) → f i ≤ 1) where
    ends-bound : (n : ℕ) (w : T.Word n) → ends n w ≤ n
    ends-bound zero tt = ≤-refl
    ends-bound (suc n) (a , w) = ≤-+-≤ (bound (E.end a)) (ends-bound n w)
    separates : (n : ℕ) (x : T.Word n) (y : T.Word (suc n))
      → Balance n x (suc n) y → Saturated (suc n) y → ⊥
    separates n x y eq sat = <-irrefl {m = n} (≤-trans
      (subst (_≤ ends (suc n) y + starts n x) (sat .fst) ≤SumLeft)
      (≤-trans (≤-reflexive (eq ∙ cong (ends n x +_) (sat .snd) ∙ N.+-zero (ends n x))) (ends-bound n x)))
