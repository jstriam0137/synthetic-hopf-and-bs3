{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LineFive where

-- A fibrewise map on the suspended tautological circle over CP⁴
-- must have bottom degree divisible by five.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.HITs.Susp using (Susp; suspFun; merid)
open import DiagonalTorus using (Line; o)
open import StemSeven.ProjectiveExtension using (circle; line)
open import ProjectiveThom using (module CP; module Block)
open import HigherLoopTarget using (Y)
open import HigherLoopSuspension using (times)
open import HigherLoopFive using (divides; unit)

module A = Block 0
open import LineChart using (line-chart)

Family = A.Family Y

Mark : ℕ → Family → Type₀
Mark n f = (z : Susp (Line o)) → fst (A.Evaluate.first f) z ≡ times n (unit (suspFun (fst circle) z))

abstract
  obstruction : (n : ℕ) (f : Family) → Mark n f → n mod 5 ≡ 0
  obstruction n f e = divides n (A.Evaluate.extend f) λ z →
    A.Evaluate.bottom f z ∙ e (A.collapse z)
      ∙ cong (λ u → times n (unit (suspFun (fst circle) u))) (sym (line-chart z))
