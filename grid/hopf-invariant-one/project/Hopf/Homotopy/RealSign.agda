{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.RealSign where

-- Actual closed H-spaces for S⁰, S¹ and S³.  The real case is handled by
-- explicit sign multiplication; no connectedness of S⁰ is assumed.
-- The missing octonionic construction is not a parameter of any result.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Homotopy.HSpace using (HSpace; S1-HSpace)
open import Cubical.HITs.Sn.Base using (S₊∙)


real-multiply : Bool → Bool → Bool
real-multiply true y = y
real-multiply false y = not y

real-left-unit : (x : Bool) → real-multiply true x ≡ x
real-left-unit x = refl

real-right-unit : (x : Bool) → real-multiply x true ≡ x
real-right-unit true = refl
real-right-unit false = refl

real-HSpace : HSpace (S₊∙ 0)
real-HSpace .HSpace.μ = real-multiply
real-HSpace .HSpace.μₗ = real-left-unit
real-HSpace .HSpace.μᵣ = real-right-unit
real-HSpace .HSpace.μₗᵣ = refl

private
  left-involution : (a x : Bool) → real-multiply a (real-multiply a x) ≡ x
  left-involution true x = refl
  left-involution false true = refl
  left-involution false false = refl

  right-involution : (a x : Bool) → real-multiply (real-multiply x a) a ≡ x
  right-involution true true = refl
  right-involution true false = refl
  right-involution false true = refl
  right-involution false false = refl

real-left-translations : (a : Bool) → isEquiv (real-multiply a)
real-left-translations a = isoToIsEquiv
  (iso (real-multiply a) (real-multiply a) (left-involution a) (left-involution a))

real-right-translations : (a : Bool) → isEquiv (λ x → real-multiply x a)
real-right-translations a = isoToIsEquiv
  (iso (λ x → real-multiply x a) (λ x → real-multiply x a)
    (right-involution a) (right-involution a))

