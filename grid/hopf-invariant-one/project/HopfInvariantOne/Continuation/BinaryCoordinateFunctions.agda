{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.BinaryCoordinateFunctions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Unit using (tt; tt*)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.SumFin as N
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Continuation.FiniteBinaryCoordinates as B

Row : ℕ → AbGroup ℓ-zero
Row n = ΠAbGroup {X = N.Fin n} (λ _ → Scalars)

unpack : (n : ℕ) → B.Cube n .fst → Row n .fst
unpack zero x ()
unpack (suc n) x (N.inl tt) = x .fst
unpack (suc n) x (N.inr i) = unpack n (x .snd) i

pack : (n : ℕ) → Row n .fst → B.Cube n .fst
pack zero f = tt*
pack (suc n) f = f (N.inl tt) , pack n (λ i → f (N.inr i))

private
  right : (n : ℕ) (f : Row n .fst) → unpack n (pack n f) ≡ f
  right zero f = funExt λ ()
  right (suc n) f = funExt λ { (N.inl tt) → refl ; (N.inr i) → funExt⁻ (right n (λ j → f (N.inr j))) i }
  left : (n : ℕ) (x : B.Cube n .fst) → pack n (unpack n x) ≡ x
  left zero x = refl
  left (suc n) (b , t) = cong (b ,_) (left n t)
  additive : (n : ℕ) (x y : B.Cube n .fst) → unpack n (AbGroupStr._+_ (B.Cube n .snd) x y)
    ≡ AbGroupStr._+_ (Row n .snd) (unpack n x) (unpack n y)
  additive zero x y = funExt λ ()
  additive (suc n) x y = funExt λ { (N.inl tt) → refl ; (N.inr i) → funExt⁻ (additive n (x .snd) (y .snd)) i }

chart : (n : ℕ) → AbGroupEquiv (B.Cube n) (Row n)
chart n .fst = isoToEquiv (iso (unpack n) (pack n) (right n) (left n))
chart n .snd = makeIsGroupHom (additive n)
