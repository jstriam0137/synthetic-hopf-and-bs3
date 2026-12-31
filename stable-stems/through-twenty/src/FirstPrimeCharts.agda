{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FirstPrimeCharts where

-- Explicit first-occurrence charts for the odd primes up to 13.
-- Every prime instance includes the corresponding stable chart,
-- all odd and even spheres, and the shifted answer on S².
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-comm; snotz)
open import Cubical.Data.Nat.Order using
  (_<_; ≤-split; pred-≤-pred; suc-≤-suc; zero-≤; ¬-<-zero)
open import Cubical.Data.Nat.Mod using (_mod_; zero-charac-gen)
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StableStems.Range using (module Stem)
open import PrimeUnits public using (Prime)
import FirstOccurrence
import FirstOccurrenceTwo
import EvenFirstOccurrence

-- A small executable certificate. All remainders for divisors
-- 2 through p−1 must be nonzero. No external prime table is used.
private
  keep : ℕ → ℕ → ℕ
  keep zero _ = 0
  keep (suc _) n = n

  previous : (m n : ℕ) → keep m n ≡ 1 → n ≡ 1
  previous zero n e = Empty.rec (snotz (sym e))
  previous (suc m) n e = e

trial : ℕ → ℕ → ℕ
trial p zero = 1
trial p (suc n) = keep (p mod (2 + n)) (trial p n)

private
  passed : (p n : ℕ) → trial p n ≡ 1 → (i : ℕ) → i < n → ¬ p mod (2 + i) ≡ 0
  passed p zero h i b e = ¬-<-zero b
  passed p (suc n) h i b e with ≤-split (pred-≤-pred b)
  ... | inl a = passed p n (previous (p mod (2 + n)) _ h) i a e
  ... | inr a = snotz (sym h ∙ cong (λ j → keep j (trial p n))
      (cong (λ k → p mod (2 + k)) (sym a) ∙ e))

abstract
  certify : (q : ℕ) → trial (3 + q) (suc q) ≡ 1 → Prime (3 + q)
  fst (certify q h) = suc-≤-suc (suc-≤-suc zero-≤)
  snd (certify q h) zero k low high e = ¬-<-zero low
  snd (certify q h) 1 k low high e = ¬-<-zero (pred-≤-pred low)
  snd (certify q h) (suc (suc i)) k low high e = passed (3 + q) (suc q) h i
    (pred-≤-pred (pred-≤-pred high)) (cong (_mod (2 + i)) (sym e ∙ ·-comm (2 + i) k)
      ∙ zero-charac-gen (2 + i) k)

-- Use exactly the torsion subgroup of the existing stable range.
-- The accompanying reducedness theorem says that this subgroup
-- contains every element killed by a power of p.
StablePrimary : ℕ → ℕ → ℕ → Group₀
StablePrimary p s k = Torsion.group (Stem.G s k)
  (π'-comm (k + (s + s)) {A = S₊∙ (Stem.dimension s k)}) p

module At (q : ℕ) (prime : Prime (3 + q)) where
  open FirstOccurrence.At q prime public using (p; C; cutoff; stem; odd-step; stable-step)

  module Stable (k : ℕ) where
    open FirstOccurrence.At.Stable q prime k public using
      (G; module Primary; chart; generator; at-one; alive; reduced; reduce)

  module Odd (r : ℕ) where
    open FirstOccurrence.At.Odd q prime r public using
      (G; module Primary; chart; generator; at-one; alive; reduced; reduce)

  module Even (r : ℕ) where
    open EvenFirstOccurrence.At.First q prime r public using
      (G; module Primary; chart; generator; at-one; alive; reduced; reduce; from-odd; to-odd)

  module Two where
    open FirstOccurrenceTwo.At q prime public using
      (G; module Primary; chart; generator; alive; reduced; reduce; below; below-power)
      renaming (marked to at-one)

  module Below (t : ℕ) (small : t < cutoff) where
    open FirstOccurrence.At.Below q prime t small public using (odd; stable; odd-power; stable-power)
    module EvenAt (r : ℕ) where
      open EvenFirstOccurrence.At.Below q prime r t small public using (free; powers)

  chart : (k : ℕ) → GroupEquiv C (StablePrimary p stem k)
  chart = Stable.chart

module Three    = At  0 (certify  0 refl)
module Five     = At  2 (certify  2 refl)
module Seven    = At  4 (certify  4 refl)
module Eleven   = At  8 (certify  8 refl)
module Thirteen = At 10 (certify 10 refl)

chart-three : (k : ℕ) → GroupEquiv (ℤGroup/ 3) (StablePrimary 3 3 k)
chart-three = Three.chart

chart-five : (k : ℕ) → GroupEquiv (ℤGroup/ 5) (StablePrimary 5 7 k)
chart-five = Five.chart

chart-seven : (k : ℕ) → GroupEquiv (ℤGroup/ 7) (StablePrimary 7 11 k)
chart-seven = Seven.chart

chart-eleven : (k : ℕ) → GroupEquiv (ℤGroup/ 11) (StablePrimary 11 19 k)
chart-eleven = Eleven.chart

chart-thirteen : (k : ℕ) → GroupEquiv (ℤGroup/ 13) (StablePrimary 13 23 k)
chart-thirteen = Thirteen.chart
