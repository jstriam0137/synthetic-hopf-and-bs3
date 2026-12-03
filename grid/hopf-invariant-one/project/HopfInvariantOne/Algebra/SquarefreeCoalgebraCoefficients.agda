{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients where

-- The literal multiplication coefficients of the finite exterior
-- algebra are the disjoint-partition coefficients. These are the
-- coefficients of its dual primitive coalgebra; no duality or May
-- comparison is assumed in proving the matrix equation below.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.FinSet using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_; Discrete)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorTensorBasis as Exterior
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as B
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as P
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Finite
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates

equalBit : Bool → Bool → Bool
equalBit false false = true
equalBit false true = false
equalBit true false = false
equalBit true true = true

equal : (n : ℕ) → B.Mask n → B.Mask n → Bool
equal zero tt tt = true
equal (suc n) (a , m) (b , l) = equalBit a b and equal n m l

equal-self : (n : ℕ) (m : B.Mask n) → equal n m m ≡ true
equal-self zero tt = refl
equal-self (suc n) (false , m) = equal-self n m
equal-self (suc n) (true , m) = equal-self n m

equal-sound : (n : ℕ) (m l : B.Mask n) → equal n m l ≡ true → m ≡ l
equal-sound zero tt tt p = refl
equal-sound (suc n) (false , m) (false , l) p = cong (false ,_) (equal-sound n m l p)
equal-sound (suc n) (false , m) (true , l) p = Empty.rec (false≢true p)
equal-sound (suc n) (true , m) (false , l) p = Empty.rec (false≢true p)
equal-sound (suc n) (true , m) (true , l) p = cong (true ,_) (equal-sound n m l p)

equal-other : (n : ℕ) (m l : B.Mask n) → ¬ m ≡ l → equal n m l ≡ false
equal-other n m l different = cases (equal n m l) refl
  where
  cases : (v : Bool) → equal n m l ≡ v → v ≡ false
  cases false p = refl
  cases true p = Empty.rec (different (equal-sound n m l p))

maybeEqual : (n : ℕ) → Maybe (B.Mask n) → B.Mask n → Bool
maybeEqual n nothing c = false
maybeEqual n (just m) c = equal n m c

splitBit : Bool → Bool → Bool → Bool
splitBit false false c = equalBit false c
splitBit false true c = equalBit true c
splitBit true false c = equalBit true c
splitBit true true c = false

partition : (n : ℕ) → B.Mask n → B.Mask n → B.Mask n → Bool
partition zero tt tt tt = true
partition (suc n) (a , m) (b , l) (c , k) = splitBit a b c and partition n m l k

private
  and-zero-right : (b : Bool) → b and false ≡ false
  and-zero-right false = refl
  and-zero-right true = refl

  prefix-equal : (n : ℕ) (b : Bool) (m : Maybe (B.Mask n)) (c : B.Mask (suc n))
    → maybeEqual (suc n) (P.prefix n b m) c ≡ equalBit b (c .fst) and maybeEqual n m (c .snd)
  prefix-equal n b nothing c = sym (and-zero-right (equalBit b (c .fst)))
  prefix-equal n b (just m) c = refl

product-coefficient : (n : ℕ) (a b c : B.Mask n)
  → maybeEqual n (P.product n a b) c ≡ partition n a b c
product-coefficient zero tt tt tt = refl
product-coefficient (suc n) (false , a) (false , b) c =
  prefix-equal n false (P.product n a b) c
  ∙ cong (equalBit false (c .fst) and_) (product-coefficient n a b (c .snd))
product-coefficient (suc n) (false , a) (true , b) c =
  prefix-equal n true (P.product n a b) c
  ∙ cong (equalBit true (c .fst) and_) (product-coefficient n a b (c .snd))
product-coefficient (suc n) (true , a) (false , b) c =
  prefix-equal n true (P.product n a b) c
  ∙ cong (equalBit true (c .fst) and_) (product-coefficient n a b (c .snd))
product-coefficient (suc n) (true , a) (true , b) c = refl

partition-sound : (n : ℕ) (a b c : B.Mask n)
  → partition n a b c ≡ true → P.product n a b ≡ just c
partition-sound n a b c p = cases (P.product n a b) refl
  where
  cases : (m : Maybe (B.Mask n)) → P.product n a b ≡ m → m ≡ just c
  cases nothing same = Empty.rec (false≢true
    (sym (cong (λ m → maybeEqual n m c) same) ∙ product-coefficient n a b c ∙ p))
  cases (just m) same = cong just (equal-sound n m c
    (sym (cong (λ m → maybeEqual n m c) same) ∙ product-coefficient n a b c ∙ p))

partition-complete : (n : ℕ) (a b c : B.Mask n)
  → P.product n a b ≡ just c → partition n a b c ≡ true
partition-complete n a b c p = sym (product-coefficient n a b c)
  ∙ cong (λ m → maybeEqual n m c) p ∙ equal-self n c

abstract
  mask-discrete : (n : ℕ) → Discrete (B.Mask n)
  mask-discrete n = isFinSet→Discrete (Finite.mask-finite n)

module Actual (n : ℕ) where
  private module C = Coordinates.Canonical (B.Mask n) (mask-discrete n) AC.Scalars

  coefficient : B.Mask n → AbGroupHom (Exterior.Coefficient n) AC.Scalars
  coefficient c .fst r = C.forward .fst (B.encode n .fst r) c
  coefficient c .snd = makeIsGroupHom λ r s →
    cong (λ x → C.forward .fst x c) (IsGroupHom.pres· (B.encode n .snd) r s)
    ∙ cong (λ f → f c) (IsGroupHom.pres· (C.forward .snd) (B.encode n .fst r) (B.encode n .fst s))

  on-monomial : (c m : B.Mask n)
    → coefficient c .fst (B.monomial n m) ≡ equal n m c
  on-monomial c m = cong (λ x → C.forward .fst x c) (B.encode-basis n m true)
    ∙ cases (mask-discrete n m c)
    where
    cases : Dec (m ≡ c)
      → C.forward .fst (B.At.coefficient n m .fst true) c ≡ equal n m c
    cases (yes same) = cong (C.forward .fst (B.At.coefficient n m .fst true)) (sym same)
      ∙ C.basis-diagonal m true ∙ sym (cong (equal n m) (sym same) ∙ equal-self n m)
    cases (no different) = C.basis-off-diagonal m c different true ∙ sym (equal-other n m c different)

  on-value : (c : B.Mask n) (m : Maybe (B.Mask n))
    → coefficient c .fst (P.value n m) ≡ maybeEqual n m c
  on-value c nothing = IsGroupHom.pres1 (coefficient c .snd)
  on-value c (just m) = on-monomial c m

  multiplication-matrix : (a b c : B.Mask n)
    → coefficient c .fst (CommRingStr._·_ (Exterior.Ring n .snd) (B.monomial n a) (B.monomial n b))
      ≡ partition n a b c
  multiplication-matrix a b c = cong (coefficient c .fst) (P.product-value n a b)
    ∙ on-value c (P.product n a b) ∙ product-coefficient n a b c
