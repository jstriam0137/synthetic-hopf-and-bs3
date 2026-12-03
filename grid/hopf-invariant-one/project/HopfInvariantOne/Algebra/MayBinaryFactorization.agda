{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayBinaryFactorization where

-- Canonical binary factorization of every actual Milnor tensor
-- monomial. The product is proved equal to the original monomial,
-- and the sum of binary-generator costs is exactly its May weight.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
import Cubical.Data.BinNat.BinNat as B
open B using (Binℕ; Pos; binℕ0; binℕpos; x0; x1)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MayBinaryWeight as Binary
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayMonomialReconstruction as MR

double-product : (k n : ℕ) → CF.twoPower (suc k) · n ≡ CF.twoPower k · doubleℕ n
double-product k n = sym (Nat.·-distribʳ (CF.twoPower k) (CF.twoPower k) n)
  ∙ Nat.·-distribˡ (CF.twoPower k) n n
  ∙ cong (CF.twoPower k ·_) (sym (Binary.double-as-add n))

module Construction (arity : ℕ) where
  module W = Weight.Construction arity
  module Reconstruction = MR.Construction arity
  open W using (Variable; cost; weight; supportBound; finiteWeight; slotWeight)
  open W.M using (Monomial; multiplicity; contribution; power)

  BinaryFactor : Type₀
  BinaryFactor = Variable × ℕ

  factorMonomial : BinaryFactor → Monomial
  factorMonomial (v , k) = power FCM.⟦ v ⟧ (CF.twoPower k)

  productFactors : List BinaryFactor → Monomial
  productFactors [] = FCM.ε
  productFactors (f ∷ fs) = factorMonomial f FCM.· productFactors fs

  sumCosts : List BinaryFactor → ℕ
  sumCosts [] = 0
  sumCosts ((v , k) ∷ fs) = cost v + sumCosts fs

  power-add : (m : Monomial) (a b : ℕ) → power m a FCM.· power m b ≡ power m (a + b)
  power-add m zero b = FCM.identityₗ (power m b)
  power-add m (suc a) b = sym (FCM.assoc m (power m a) (power m b))
    ∙ cong (m FCM.·_) (power-add m a b)

  product-append : (xs ys : List BinaryFactor)
    → productFactors (xs ++ ys) ≡ productFactors xs FCM.· productFactors ys
  product-append [] ys = sym (FCM.identityₗ (productFactors ys))
  product-append (x ∷ xs) ys = cong (factorMonomial x FCM.·_) (product-append xs ys)
    ∙ FCM.assoc (factorMonomial x) (productFactors xs) (productFactors ys)

  costs-append : (xs ys : List BinaryFactor) → sumCosts (xs ++ ys) ≡ sumCosts xs + sumCosts ys
  costs-append [] ys = refl
  costs-append ((v , k) ∷ xs) ys = cong (cost v +_) (costs-append xs ys)
    ∙ Nat.+-assoc (cost v) (sumCosts xs) (sumCosts ys)

  mutual
    factorsBin : Variable → ℕ → Binℕ → List BinaryFactor
    factorsBin v offset binℕ0 = []
    factorsBin v offset (binℕpos p) = factorsPos v offset p

    factorsPos : Variable → ℕ → Pos → List BinaryFactor
    factorsPos v offset (x0 p) = factorsPos v (suc offset) p
    factorsPos v offset (x1 b) = (v , offset) ∷ factorsBin v (suc offset) b

  mutual
    binary-product : (v : Variable) (offset : ℕ) (b : Binℕ)
      → productFactors (factorsBin v offset b) ≡ power FCM.⟦ v ⟧ (CF.twoPower offset · B.Binℕ→ℕ b)
    binary-product v offset binℕ0 = cong (power FCM.⟦ v ⟧) (Nat.0≡m·0 (CF.twoPower offset))
    binary-product v offset (binℕpos p) = positive-product v offset p

    positive-product : (v : Variable) (offset : ℕ) (p : Pos)
      → productFactors (factorsPos v offset p) ≡ power FCM.⟦ v ⟧ (CF.twoPower offset · B.Pos→ℕ p)
    positive-product v offset (x0 p) = positive-product v (suc offset) p
      ∙ cong (power FCM.⟦ v ⟧) (double-product offset (B.Pos→ℕ p))
    positive-product v offset (x1 b) =
      cong (power FCM.⟦ v ⟧ (CF.twoPower offset) FCM.·_) (binary-product v (suc offset) b)
      ∙ power-add FCM.⟦ v ⟧ (CF.twoPower offset) (CF.twoPower (suc offset) · B.Binℕ→ℕ b)
      ∙ cong (power FCM.⟦ v ⟧)
          (cong (CF.twoPower offset +_) (double-product offset (B.Binℕ→ℕ b))
            ∙ sym (Nat.·-suc (CF.twoPower offset) (doubleℕ (B.Binℕ→ℕ b))))

  mutual
    binary-cost : (v : Variable) (offset : ℕ) (b : Binℕ)
      → sumCosts (factorsBin v offset b) ≡ cost v · Binary.count b
    binary-cost v offset binℕ0 = Nat.0≡m·0 (cost v)
    binary-cost v offset (binℕpos p) = positive-cost v offset p

    positive-cost : (v : Variable) (offset : ℕ) (p : Pos)
      → sumCosts (factorsPos v offset p) ≡ cost v · Binary.countPos p
    positive-cost v offset (x0 p) = positive-cost v (suc offset) p
    positive-cost v offset (x1 b) = cong (cost v +_) (binary-cost v (suc offset) b)
      ∙ sym (Nat.·-suc (cost v) (Binary.count b))

  factorsFor : Variable → ℕ → List BinaryFactor
  factorsFor v n = factorsBin v 0 (B.ℕ→Binℕ n)

  factorsFor-product : (v : Variable) (n : ℕ)
    → productFactors (factorsFor v n) ≡ power FCM.⟦ v ⟧ n
  factorsFor-product v n = binary-product v 0 (B.ℕ→Binℕ n)
    ∙ cong (power FCM.⟦ v ⟧) (Nat.·-identityˡ (B.Binℕ→ℕ (B.ℕ→Binℕ n)) ∙ B.ℕ→Binℕ→ℕ n)

  factorsFor-cost : (v : Variable) (n : ℕ)
    → sumCosts (factorsFor v n) ≡ cost v · Binary.popcount n
  factorsFor-cost v n = binary-cost v 0 (B.ℕ→Binℕ n)

  flattenFin : (n : ℕ) → (Fin n → List BinaryFactor) → List BinaryFactor
  flattenFin zero f = []
  flattenFin (suc n) f = f fzero ++ flattenFin n (λ s → f (fsuc s))

  flatten-product : (n : ℕ) (f : Fin n → List BinaryFactor)
    → productFactors (flattenFin n f) ≡ Reconstruction.productFin n (λ s → productFactors (f s))
  flatten-product zero f = refl
  flatten-product (suc n) f = product-append (f fzero) (flattenFin n (λ s → f (fsuc s)))
    ∙ cong (productFactors (f fzero) FCM.·_) (flatten-product n (λ s → f (fsuc s)))

  flatten-cost : (n : ℕ) (f : Fin n → List BinaryFactor)
    → sumCosts (flattenFin n f) ≡ Weight.sumFin n (λ s → sumCosts (f s))
  flatten-cost zero f = refl
  flatten-cost (suc n) f = costs-append (f fzero) (flattenFin n (λ s → f (fsuc s)))
    ∙ cong (sumCosts (f fzero) +_) (flatten-cost n (λ s → f (fsuc s)))

  productFin-cong : (n : ℕ) (f g : Fin n → Monomial)
    → ((s : Fin n) → f s ≡ g s) → Reconstruction.productFin n f ≡ Reconstruction.productFin n g
  productFin-cong zero f g equal = refl
  productFin-cong (suc n) f g equal = cong₂ FCM._·_ (equal fzero)
    (productFin-cong n (λ s → f (fsuc s)) (λ s → g (fsuc s)) (λ s → equal (fsuc s)))

  levelFactors : ℕ → Monomial → List BinaryFactor
  levelFactors j m = flattenFin arity (λ s → factorsFor (s , j) (multiplicity (s , j) m))

  level-product : (j : ℕ) (m : Monomial)
    → productFactors (levelFactors j m) ≡ Reconstruction.levelProduct j m
  level-product j m = flatten-product arity (λ s → factorsFor (s , j) (multiplicity (s , j) m))
    ∙ productFin-cong arity (λ s → productFactors (factorsFor (s , j) (multiplicity (s , j) m)))
      (λ s → power FCM.⟦ s , j ⟧ (multiplicity (s , j) m))
      (λ s → factorsFor-product (s , j) (multiplicity (s , j) m))

  level-cost : (j : ℕ) (m : Monomial) → sumCosts (levelFactors j m) ≡ slotWeight j m
  level-cost j m = flatten-cost arity (λ s → factorsFor (s , j) (multiplicity (s , j) m))
    ∙ Weight.sumFin-cong arity (λ s → sumCosts (factorsFor (s , j) (multiplicity (s , j) m)))
      (λ s → contribution (s , j) m) (λ s → factorsFor-cost (s , j) (multiplicity (s , j) m))

  factorsBelow : ℕ → Monomial → List BinaryFactor
  factorsBelow zero m = []
  factorsBelow (suc bound) m = levelFactors bound m ++ factorsBelow bound m

  factorsBelow-product : (bound : ℕ) (m : Monomial)
    → productFactors (factorsBelow bound m) ≡ Reconstruction.reconstruct bound m
  factorsBelow-product zero m = refl
  factorsBelow-product (suc bound) m = product-append (levelFactors bound m) (factorsBelow bound m)
    ∙ cong₂ FCM._·_ (level-product bound m) (factorsBelow-product bound m)

  factorsBelow-cost : (bound : ℕ) (m : Monomial) → sumCosts (factorsBelow bound m) ≡ finiteWeight bound m
  factorsBelow-cost zero m = refl
  factorsBelow-cost (suc bound) m = costs-append (levelFactors bound m) (factorsBelow bound m)
    ∙ cong₂ _+_ (level-cost bound m) (factorsBelow-cost bound m)

  binaryFactors : Monomial → List BinaryFactor
  binaryFactors m = factorsBelow (supportBound m) m

  binary-factorization : (m : Monomial) → productFactors (binaryFactors m) ≡ m
  binary-factorization m = factorsBelow-product (supportBound m) m ∙ Reconstruction.reconstruct-monomial m

  weight-factorization : (m : Monomial) → sumCosts (binaryFactors m) ≡ weight m
  weight-factorization m = factorsBelow-cost (supportBound m) m
