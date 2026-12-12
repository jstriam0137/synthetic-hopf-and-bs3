{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveCollapse where

-- A map that vanishes at the preceding projective stage factors
-- through the suspension of the attaching sphere. The factorization
-- is taken before applying any torsion estimates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp; north; south; merid; congSuspEquiv)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
open import StemSeven.ProjectiveExtension using (module CP; module Sphere; total; power; L)
open import StemSeven.CircleExponents using (Exponent)
open import Cubical.Homotopy.Group.Base using (π'Gr)

private
  module On (n : ℕ) (f : CP.HP (suc n) → L)
    (nul : (z : CP.HP n) → f (CP.inclusion n z) ≡ refl) where
    chart = CP.Successor.successor n
    cell = P.Pushout (CP.projection n) (λ _ → tt)
    g : cell → L
    g = f ∘ invEq chart
    bottom : (z : CP.HP n) → g (P.inl z) ≡ refl
    bottom z = cong f (retEq chart (CP.inclusion n z)) ∙ nul z

    quotient : cell → Susp (CP.Total n)
    quotient (P.inl _) = north
    quotient (P.inr _) = south
    quotient (P.push a i) = merid a i

    r : Susp (CP.Total n) → L
    r north = refl
    r south = g (P.inr tt)
    r (merid a i) = (sym (bottom (CP.projection n a)) ∙ cong g (P.push a)) i

    compare : (v : cell) → g v ≡ r (quotient v)
    compare (P.inl z) = bottom z
    compare (P.inr _) = refl
    compare (P.push a i) j = compPath-filler' (sym (bottom (CP.projection n a))) (cong g (P.push a)) j i

    sphere = congSuspEquiv (total n)
    collapse : CP.HP (suc n) → S₊ (suc (suc (n + n)))
    collapse = fst sphere ∘ quotient ∘ fst chart
    factor : S₊ (suc (suc (n + n))) → L
    factor = r ∘ invEq sphere

    triangle : (v : CP.HP (suc n)) → f v ≡ factor (collapse v)
    triangle v = cong f (sym (retEq chart v)) ∙ compare (fst chart v)
      ∙ cong r (sym (retEq sphere (quotient (fst chart v))))

abstract
  step : (n d : ℕ) → Exponent d (π'Gr (suc (suc (n + n))) (S₊∙ 3))
    → (f : CP.HP (suc n) → L) → ((z : CP.HP n) → f (CP.inclusion n z) ≡ refl)
    → PT.∥ ((v : CP.HP (suc n)) → power d (f v) ≡ refl) ∥₁
  step n d exp f nul = PT.map (λ p v → cong (power d) (A.triangle v) ∙ p (A.collapse v))
    (S.to-null d (exp S.value))
    where
    module A = On n f nul
    module S = Sphere (suc (n + n)) A.factor

-- This form retains the quotient map, for use when precomposition
-- with a further attaching sphere reduces the exponent.
module Factor (n : ℕ) (f : CP.HP (suc n) → L)
  (nul : (z : CP.HP n) → f (CP.inclusion n z) ≡ refl) where
  open On n f nul public using (collapse; factor; triangle)
