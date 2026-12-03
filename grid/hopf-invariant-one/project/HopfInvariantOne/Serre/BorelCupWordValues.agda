{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelCupWordValues where

-- Evaluate the two exponent vectors of an initial Borel word as actual
-- cup products. The output degrees are the model's own coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_; 1ₕ)
import HopfInvariantOne.Serre.BorelFiniteCoordinates as C
import HopfInvariantOne.Serre.BorelInitialWords as W

module Products (X : Type₀) where
  H : ℕ → Type₀
  H n = coHom n ℤ/2 X

  unit : H 0
  unit = 1ₕ {G'' = ℤ/2Ring}

  cup : ∀ n m → H n → H m → H (n + m)
  cup n m x y = subst H (PlusBis.+'≡+ n m)
    (_⌣_ {G'' = ℤ/2Ring} {A = X} {n = n} {m = m} x y)

  power : ∀ n m → H n → H (m · n)
  power n zero x = unit
  power n (suc m) x = cup n (m · n) x (power n m x)

  selected : ∀ b n → H n → H (C.bit b n)
  selected false n x = unit
  selected true n x = x

module Words (X Y : Type₀) where
  module Base = Products X
  module Fiber = Products Y

  factors : ∀ h (a : F.Fin h → ℕ)
    (base : (i : F.Fin h) → Base.H (2 + a i))
    (fiber : (i : F.Fin h) → Fiber.H (suc (a i)))
    (z : W.Word (C.list h a)) →
    Base.H (W.coord (C.list h a) z .fst) × Fiber.H (W.coord (C.list h a) z .snd)
  factors zero a base fiber z = Base.unit , Fiber.unit
  factors (suc h) a base fiber ((m , false) , z) =
    Base.cup (m · (2 + a F.zero)) _ (Base.power _ m (base F.zero)) (tail .fst) , tail .snd
    where tail = factors h (λ i → a (F.suc i)) (λ i → base (F.suc i)) (λ i → fiber (F.suc i)) z
  factors (suc h) a base fiber ((m , true) , z) =
    Base.cup (m · (2 + a F.zero)) _ (Base.power _ m (base F.zero)) (tail .fst) ,
    Fiber.cup (suc (a F.zero)) _ (fiber F.zero) (tail .snd)
    where tail = factors h (λ i → a (F.suc i)) (λ i → base (F.suc i)) (λ i → fiber (F.suc i)) z
