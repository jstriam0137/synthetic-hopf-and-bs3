{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorTensorBasis where

-- The actual finite tensor complex has the genuine direct-sum basis
-- indexed by a vector of natural resolution degrees. Its coefficient
-- ring is the iterated dual-number exterior ring. This is an equivalence
-- of actual abelian groups, rather than a finite-dimensional rank claim.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.DirectProduct
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PolynomialDerivation as PD
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.ExteriorOneResolution as One
import HopfInvariantOne.Algebra.ExteriorTensorResolution as Total
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Coeff
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sum
import HopfInvariantOne.Algebra.TensorDirectSum as Distribute
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor

Ring : ℕ → CommRing ℓ-zero
Ring zero = BoolCR
Ring (suc n) = PD.Dual.ring (Ring n)

Coefficient : ℕ → AbGroup ℓ-zero
Coefficient n = CommRing→AbGroup (Ring n)

two-zero : (n : ℕ)
  → CommRingStr._+_ (Ring n .snd)
      (CommRingStr.1r (Ring n .snd)) (CommRingStr.1r (Ring n .snd))
    ≡ CommRingStr.0r (Ring n .snd)
two-zero zero = refl
two-zero (suc n) = ΣPathP (two-zero n , CommRingStr.+IdL (Ring n .snd) (CommRingStr.0r (Ring n .snd)))

double-zero : (n : ℕ) (x : Coefficient n .fst)
  → AbGroupStr._+_ (Coefficient n .snd) x x ≡ AbGroupStr.0g (Coefficient n .snd)
double-zero n = CF.CharacteristicTwo.double-zero (Ring n) (two-zero n)

module Coefficients (n : ℕ) where
  private module C = Coeff.Construction (Coefficient n) (double-zero n)

  pair-equivalence : AbGroupEquiv (AbDirProd (Coefficient n) (Coefficient n)) (Coefficient (suc n))
  pair-equivalence .fst = isoToEquiv (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl))
  pair-equivalence .snd = makeIsGroupHom (λ _ _ → refl)

  equivalence : AbGroupEquiv (One.Coefficients.A ⨂ Coefficient n) (Coefficient (suc n))
  equivalence = compGroupEquiv C.equivalence pair-equivalence

  pure : (a : One.Coefficients.A .fst) (b : Coefficient n .fst)
    → equivalence .fst .fst (a ⊗ b)
      ≡ (Coeff.Scalar.scale (Coefficient n) (a .fst) b , Coeff.Scalar.scale (Coefficient n) (a .snd) b)
  pure a b = refl

Index : ℕ → Type₀
Index zero = Unit
Index (suc n) = ℕ × Index n

degree : (n : ℕ) → Index n → ℕ
degree zero i = zero
degree (suc n) i = i .fst + degree n (i .snd)

module Basis (n : ℕ) where
  private module S = Selection.Construction (Index n) (λ _ → Coefficient n)

  Group : AbGroup ℓ-zero
  Group = S.Total

  basis : (i : Index n) → AbGroupHom (Coefficient n) Group
  basis = S.basis

equivalence : (n : ℕ) → AbGroupEquiv (Total.Group n) (Basis.Group n)
equivalence zero = invGroupEquiv (Sum.Singleton.equivalence (Coefficient zero))
equivalence (suc n) = compGroupEquiv
  (Tensor.Equivalence.equivalence idGroupEquiv (equivalence n))
  (compGroupEquiv
    (Distribute.Construction.equivalence ℕ (Index n) (λ _ → One.Coefficients.A) (λ _ → Coefficient n))
    (Sum.Components.equivalence (Index (suc n))
      (λ _ → One.Coefficients.A ⨂ Coefficient n) (λ _ → Coefficient (suc n))
      (λ _ → Coefficients.equivalence n)))

encode : (n : ℕ) → AbGroupHom (Total.Group n) (Basis.Group n)
encode n = GroupEquiv→GroupHom (equivalence n)

decode : (n : ℕ) → AbGroupHom (Basis.Group n) (Total.Group n)
decode n = GroupEquiv→GroupHom (invGroupEquiv (equivalence n))

encode-decode : (n : ℕ) (x : Basis.Group n .fst) → encode n .fst (decode n .fst x) ≡ x
encode-decode n = secEq (equivalence n .fst)

decode-encode : (n : ℕ) (x : Total.Group n .fst) → decode n .fst (encode n .fst x) ≡ x
decode-encode n = retEq (equivalence n .fst)
