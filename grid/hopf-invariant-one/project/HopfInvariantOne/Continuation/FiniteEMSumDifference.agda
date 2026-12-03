{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.FiniteEMSumDifference where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  using (_+ₖ_; _-ₖ_; -ₖ_; -distrₖ; commₖ; assocₖ; rCancelₖ)
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Evaluation

module At (d : ℕ) where
  private
    Z = EM ℤ/2 d
    add = _+ₖ_ {G = ℤ/2} {n = d}
    sub = _-ₖ_ {G = ℤ/2} {n = d}
    neg = -ₖ_ {G = ℤ/2} {n = d}
    medial : (x y z t : Z) → add (add x y) (add z t) ≡ add (add x z) (add y t)
    medial x y z t = sym (assocₖ d x y (add z t))
      ∙ cong (add x) (assocₖ d y z t ∙ cong (λ u → add u t) (commₖ d y z) ∙ sym (assocₖ d z y t))
      ∙ assocₖ d x z (add y t)
    distribute : (x y z t : Z) → add (sub x y) (sub z t) ≡ sub (add x z) (add y t)
    distribute x y z t = medial x (neg y) z (neg t) ∙ cong (add (add x z)) (sym (-distrₖ d y t))

  difference : {Y Y′ : Type₀} (u v : Y) (z : Y′) (n : ℕ)
    (f : F.Fin n → Y → Z) (g : F.Fin n → Y′ → Z)
    → ((i : F.Fin n) → g i z ≡ sub (f i u) (f i v))
    → Evaluation.Sum.total Y′ ℤ/2 d n g z
      ≡ sub (Evaluation.Sum.total Y ℤ/2 d n f u) (Evaluation.Sum.total Y ℤ/2 d n f v)
  difference u v z zero f g eq = sym (rCancelₖ d (0ₖ d))
  difference u v z (suc n) f g eq =
    cong₂ add (eq F.zero) (difference u v z n (λ i → f (F.suc i)) (λ i → g (F.suc i)) (λ i → eq (F.suc i)))
    ∙ distribute (f F.zero u) (f F.zero v) _ _
