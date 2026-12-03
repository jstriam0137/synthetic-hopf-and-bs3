{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.AdemCoefficientWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Nat.Order.Inductive as I
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
open import HopfInvariantOne.Algebra.AdemBinomial using (special-degree; special-left-coefficient; special-right-coefficient)
import HopfInvariantOne.Algebra.LucasParity as Lucas
import HopfInvariantOne.Algebra.AdemSuspensionDegree as Degree
open import HopfInvariantOne.SteenrodSource.CoefficientWords
open import HopfInvariantOne.SteenrodSource.QuadraticBinomial using (scaleₖ)
open import HopfInvariantOne.SteenrodSource.MasterWindowArithmetic using (output-degree)
open import HopfInvariantOne.SteenrodSource.MasterWindows
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent

abstract
  sum-only-zero-index : (L n : ℕ) (f : ℕ → EM ℤ/2 L)
    → ((j : ℕ) → 0 < j → j ≤ n → f j ≡ 0ₖ L)
    → sumBelowₖ L (suc n) f ≡ f 0
  sum-only-zero-index L zero f vanish = rUnitₖ L (f 0)
  sum-only-zero-index L (suc n) f vanish =
    cong₂ (_+ₖ_ {G = ℤ/2} {n = L}) (vanish (suc n) zero-<suc (0 , refl))
      (sum-only-zero-index L n f (λ j positive bound → vanish j positive (≤-trans bound (1 , refl))))
    ∙ lUnitₖ L (f 0)

module Special (a b k : ℕ) (admissible : a I.<ᵗ 2 · b) (below : a I.<ᵗ 2 ^ k) where
  N : ℕ
  N = special-degree b k
  L : ℕ
  L = output-degree N a b

  abstract
    left-reduces : (x : EM ℤ/2 N)
      → sumBelowₖ L (suc a) (left-terms N a b x) ≡ W N L b x
    left-reduces x = sum-only-zero-index L a (left-terms N a b x)
        (λ j positive bound → cong (λ bit → scaleₖ L bit (W N L (b + j) x))
          (special-left-coefficient b k j (I.<→<ᵗ positive)
            (I.<→<ᵗ (≤<-trans bound (I.<ᵗ→< below)))))
      ∙ cong (λ bit → scaleₖ L bit (W N L (b + 0) x)) (choose₂-zero-right (N ∸ b))
      ∙ cong (λ i → W N L i x) (+-zero b)

    right-reduces : (x : EM ℤ/2 N)
      → sumBelowₖ L (suc (half a)) (right-terms N a b x)
        ≡ word-sum N L (suc (half a))
            (λ j → choose₂ (b ∸ suc j) (a ∸ (2 · j))) (λ j → j) x
    right-reduces x = Sum.sum-cong L (suc (half a)) (right-terms N a b x)
      (λ j → scaleₖ L (choose₂ (b ∸ suc j) (a ∸ (2 · j))) (W N L j x))
      (λ j bound → cong (λ bit → scaleₖ L bit (W N L j x))
        (special-right-coefficient a b k j below
          (I.<→<ᵗ (≤<-trans (pred-≤-pred bound) half-less))))
      where
      half-less : half a < b
      half-less = I.<ᵗ→< (Lucas.half-less-double a b
        (subst (a I.<ᵗ_) (sym (Lucas.double-is-two-times b)) admissible))

    large-adem : 2 · a + b ≤ N
      → Identity.Law b (suc (half a))
          (λ j → choose₂ (b ∸ suc j) (a ∸ (2 · j))) (λ j → j) N L
    large-adem large x = sym (left-reduces x)
      ∙ Window.coefficient-master N a b large x
      ∙ right-reduces x

-- All input degrees, including the unstable zero tails. A sufficiently
-- large explicit special degree supplies the actual master coefficient
-- relation; actual circle-cup stability descends it back to the input.
-- No Adem law, coefficient relation, stability or normalization is an
-- unproved field in this theorem.
abstract
  coefficient-Adem : (N a b : ℕ) → a I.<ᵗ 2 · b
    → (x : EM ℤ/2 N)
    → W N (N + (a + b)) b x
      ≡ word-sum N (N + (a + b)) (suc (half a))
          (λ j → choose₂ (b ∸ suc j) (a ∸ (2 · j))) (λ j → j) x
  coefficient-Adem N a b admissible =
    Identity.lower-to b (suc (half a))
      (λ j → choose₂ (b ∸ suc j) (a ∸ (2 · j))) (λ j → j)
      N D.degree (a + b) D.above-input
      (Special.large-adem a b D.exponent admissible D.operation-below-power D.above-double-operation-sum)
    where
    module D = Degree.Choice N a b
