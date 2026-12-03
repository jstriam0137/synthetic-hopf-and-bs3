{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorBinomial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _∸_) renaming (_+_ to _+ℕ_; _·_ to _·ℕ_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.FinData using (Fin; toℕ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.BigOps
open import Cubical.Tactics.CommRingSolver
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
import HopfInvariantOne.Algebra.BinomialParity as BP
import HopfInvariantOne.Algebra.MilnorProjection as MP

module InCharacteristicTwo {ℓ} (R : CommRing ℓ)
  (characteristic-two : let open CommRingStr (snd R) in 1r + 1r ≡ 0r) where

  open CommRingStr (snd R)
  open Exponentiation R
  open Sum (CommRing→Ring R)
  module B = BP.InCharacteristicTwo R characteristic-two
  module M = MP.InRing R

  shifted-monomial : (X Y q : fst R) (i j c d : ℕ)
    → ((q · (X ^ i)) · (Y ^ j)) · ((X ^ c) · (Y ^ d))
      ≡ (q · (X ^ (i +ℕ c))) · (Y ^ (j +ℕ d))
  shifted-monomial X Y q i j c d = rearrange
    ∙ cong₂ _·_
      (cong (q ·_) (·-of-^-is-^-of-+ X i c))
      (·-of-^-is-^-of-+ Y j d)
    where
    rearrange : ((q · (X ^ i)) · (Y ^ j)) · ((X ^ c) · (Y ^ d))
      ≡ (q · ((X ^ i) · (X ^ c))) · ((Y ^ j) · (Y ^ d))
    rearrange = solve! R

  projected-coproduct-binomial : (X Y : fst R) (a b : ℕ)
    → M.deltaProjection X Y (MP.monomial a b [])
      ≡ ∑ {n = suc a} (λ i →
          (B.coefficient (choose₂ a (toℕ i)) · (X ^ (toℕ i +ℕ (2 ·ℕ b))))
          · (Y ^ ((a ∸ toℕ i) +ℕ b)))
  projected-coproduct-binomial X Y a b =
    M.deltaProjection-xy X Y a b
    ∙ cong (((X + Y) ^ a) ·_)
      (^-ldist-· (X ^ 2) Y b
       ∙ cong (_· (Y ^ b)) (sym (^-rdist-·ℕ X 2 b)))
    ∙ cong (_· shift) (B.binomial-parity a X Y)
    ∙ ∑Mulldist {n = suc a} shift terms
    ∙ ∑Ext {n = suc a} (λ i →
        shifted-monomial X Y (B.coefficient (choose₂ a (toℕ i)))
          (toℕ i) (a ∸ toℕ i) (2 ·ℕ b) b)
    where
    shift = (X ^ (2 ·ℕ b)) · (Y ^ b)
    terms : Fin (suc a) → fst R
    terms = λ i → (B.coefficient (choose₂ a (toℕ i)) · (X ^ toℕ i))
      · (Y ^ (a ∸ toℕ i))
