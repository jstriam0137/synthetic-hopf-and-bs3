{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.VertexColorings where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-refl)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import HopfInvariantOne.Algebra.DyadicExponents as L

paint : List ℕ → ℕ → ℕ
paint [] i = 0
paint (a ∷ xs) i with N.discreteℕ i a
... | yes _ = 1
... | no _ = paint xs i
bounded : (xs : List ℕ) (i : ℕ) → paint xs i ≤ 1
bounded [] i = zero-≤
bounded (a ∷ xs) i with N.discreteℕ i a
... | yes _ = ≤-refl
... | no _ = bounded xs i
marked : (xs : List ℕ) (i : ℕ) → L.Member i xs → paint xs i ≡ 1
marked (a ∷ xs) i mem with N.discreteℕ i a
... | yes _ = refl
... | no neq with mem
... | inl same = Empty.rec (neq same)
... | inr other = marked xs i other
unmarked : (xs : List ℕ) (i : ℕ) → L.Absent i xs → paint xs i ≡ 0
unmarked [] i absent = refl
unmarked (a ∷ xs) i absent with N.discreteℕ i a
... | yes same = Empty.rec (absent .fst same)
... | no _ = unmarked xs i (absent .snd)
