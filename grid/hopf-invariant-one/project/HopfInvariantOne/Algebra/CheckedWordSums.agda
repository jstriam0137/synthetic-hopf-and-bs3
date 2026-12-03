{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CheckedWordSums where

-- Finite additive sums of actual graded word representatives. The
-- deciding proofs are carried with their words, never chosen later.

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Edge
import HopfInvariantOne.Algebra.AtomicEdgeGradings as Grade

hom-total : {I : Type₀} (G H : AbGroup ℓ-zero) (h : AbGroupHom G H) (f : I → G .fst) (xs : List I)
  → h .fst (Edge.total G f xs) ≡ Edge.total H (λ i → h .fst (f i)) xs
hom-total G H h f [] = IsGroupHom.pres1 (h .snd)
hom-total G H h f (x ∷ xs) = IsGroupHom.pres· (h .snd) (f x) (Edge.total G f xs)
  ∙ cong (AbGroupStr._+_ (H .snd) (h .fst (f x))) (hom-total G H h f xs)

sum-cong : {I : Type₀} (G : AbGroup ℓ-zero) (f g : I → G .fst) → ((i : I) → f i ≡ g i)
  → (xs : List I) → Edge.total G f xs ≡ Edge.total G g xs
sum-cong G f g p [] = refl
sum-cong G f g p (x ∷ xs) = cong₂ (AbGroupStr._+_ (G .snd)) (p x) (sum-cong G f g p xs)

module Checked {I J : Type₀} (P : I → Type₀) (assign : (i : I) → P i → J) where
  list : {xs : List I} → Grade.Each P xs → List J
  list Grade.nil = []
  list (Grade.cons {a} p tail) = assign a p ∷ list tail

  sum-matching : (G : AbGroup ℓ-zero) (from : I → G .fst) (to : J → G .fst)
    → ((i : I) (p : P i) → from i ≡ to (assign i p))
    → {xs : List I} (good : Grade.Each P xs) → Edge.total G from xs ≡ Edge.total G to (list good)
  sum-matching G f g eq Grade.nil = refl
  sum-matching G f g eq (Grade.cons {a} p tail) = cong₂ (AbGroupStr._+_ (G .snd)) (eq a p) (sum-matching G f g eq tail)
