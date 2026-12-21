{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairNorm where

-- Unordered external cup product. Its restriction to the ordinary
-- pair is cup, and its restriction to constant labels is the power.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (true; false)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Unordered using (UnordJoinR-funct)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.EilenbergMacLane.Order2 using (EM₁-ℤ/2→RP∞')
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
  using (SteenrodFun; SteenrodFunBool; S; ∑RP∞'const)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2 using (⌣ₖ₂)
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.SqExtended
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import SphericalPower using (K; o)
open import RelativePair
open PlusBis

U : K 1 → Two
U = EM₁-ℤ/2→RP∞'

module Norm (n : ℕ) (b : S₊∙ n →∙ EM∙ ℤ/2 n) where
  open Labels n
  abstract
    norm : (I : Two) → Relative I (double n)
    norm I = (λ g → subst K (∑RP∞'const I n) (S I (λ _ → n) (λ i → fst b (g i)))) ,
      λ g w → cong (subst K (∑RP∞'const I n)) (snd (SteenrodFun I (λ _ → n))
        (λ i → fst b (g i)) (UnordJoinR-funct
          {A = λ i → g i ≡ pt X} {B = λ i → fst b (g i) ≡ o n}
          (λ i p → cong (fst b) p ∙ snd b) w)) ∙ subst-EM-0ₖ (∑RP∞'const I n)

    diagonal : (s : S₊ n) (t : K 1) → fst (norm (U t)) (λ _ → s) ≡ power n (fst b s) t
    diagonal s t = sym (power-source n (fst b s) t)

    ordered : (g : Lab standard) → fst (norm standard) g ≡
      ⌣ₖ₂ {n = n} {m = n} (fst b (g true)) (fst b (g false))
    ordered g = degree-loop (double n) (∑RP∞'const standard n)
      (S standard (λ _ → n) (λ i → fst b (g i))) ∙ SteenrodFunBool (λ _ → n) (λ i → fst b (g i))

module Operations (n : ℕ) where
  open Labels n
  zero-class : (I : Two) (m : ℕ) → Relative I m
  zero-class I m = (λ _ → o m) , λ _ _ → refl
  square : (I : Two) (m j : ℕ) → Relative I m → Relative I (m + j)
  square I m j (f , p) = (λ g → Sq⁺ m j (f g)) ,
    λ g w → cong (Sq⁺ m j) (p g w) ∙ Sq⁺-zero m j
