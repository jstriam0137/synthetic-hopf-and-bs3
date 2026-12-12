{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module HigherLoopFive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; snotz; discreteℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.HITs.Sn using (S₊)
import Cubical.Data.Empty as Empty
open import StemSeven.ProjectiveExtension public using (module CP; line)
open import StemSeven.FourthStem using (q; chart; fourth-stem; eta-onto)
import StemSeven.SixKernel as Six
open import BS3OctonionicProjection using (projection; spherical)
open import HigherLoopTarget public using (W)
open import HigherLoopTarget using (B)
open import HigherLoopSuspension using (iterate)
open import HigherLoopComparison public using (incl)
open import HigherLoopSuspension public using (times; raise)
open import HigherLoopObstruction public using (unit; Bottom)
import HigherLoopObstruction as O

private
  once : (A : Pointed₀) (u : S₊ 2 → typ (Ω A)) →
    ((n : ℕ) → ¬ n mod 5 ≡ 0 → (g : CP.HP 5 → typ (Ω A)) →
      ¬ ((x : CP.HP 1) → g (incl x) ≡ iterate A n (u (fst line x)))) →
    (g : CP.HP 5 → typ (Ω A)) → ¬ ((x : CP.HP 1) → g (incl x) ≡ u (fst line x))
  once A u reject g h = reject 1 snotz g (λ x → h x ∙ rUnit (u (fst line x)))

  kernel : O.Kernel
  kernel = Six.On.kernel q chart fourth-stem projection spherical

open O.On fourth-stem eta-onto kernel public using (no-extension)

abstract
  divides : (n : ℕ) (g : CP.HP 5 → W) → Bottom n g → n mod 5 ≡ 0
  divides n g h = check (discreteℕ (n mod 5) 0)
    where
    check : Dec (n mod 5 ≡ 0) → n mod 5 ≡ 0
    check (yes p) = p
    check (no p) = Empty.rec (no-extension n p g h)

  no-unit : (g : CP.HP 5 → W) → ¬ ((x : CP.HP 1) → g (incl x) ≡ unit (fst line x))
  no-unit = once B unit no-extension
