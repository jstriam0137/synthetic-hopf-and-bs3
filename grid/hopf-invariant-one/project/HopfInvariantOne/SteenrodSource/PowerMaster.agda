{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.PowerMaster where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.HITs.RPn.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.EilenbergMacLane.Order2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.MasterTheorem
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (total-family)

abstract
  constant-S-transport : (X : RP∞' ℓ-zero) {n m : ℕ} (p : n ≡ m) (a : EM ℤ/2 n)
    → S X (λ _ → m) (λ _ → subst (EM ℤ/2) p a)
      ≡ subst (EM ℤ/2) (cong (λ k → ∑RP∞' X (λ _ → k)) p)
          (S X (λ _ → n) (λ _ → a))
  constant-S-transport X {n} = J
    (λ m p → (a : EM ℤ/2 n)
      → S X (λ _ → m) (λ _ → subst (EM ℤ/2) p a)
        ≡ subst (EM ℤ/2) (cong (λ k → ∑RP∞' X (λ _ → k)) p)
            (S X (λ _ → n) (λ _ → a)))
    (λ a → cong (λ z → S X (λ _ → n) (λ _ → z)) (transportRefl a)
      ∙ sym (transportRefl _))

  RPpower : (X : RP∞' ℓ-zero) (n : ℕ) → EM ℤ/2 n → EM ℤ/2 (double n)
  RPpower X n a = subst (EM ℤ/2) (∑RP∞'const X n) (S X (λ _ → n) (λ _ → a))

  nested-degree : (X Y : RP∞' ℓ-zero) (n : ℕ)
    → ∑RP∞' X (λ _ → ∑RP∞' Y (λ _ → n)) ≡ double (double n)
  nested-degree X Y n = cong (λ k → ∑RP∞' X (λ _ → k)) (∑RP∞'const Y n)
    ∙ ∑RP∞'const X (double n)

  nested-normalize : (X Y : RP∞' ℓ-zero) (n : ℕ) (a : EM ℤ/2 n)
    → RPpower X (double n) (RPpower Y n a)
      ≡ subst (EM ℤ/2) (nested-degree X Y n)
          (S X (λ _ → ∑RP∞' Y (λ _ → n)) (λ _ → S Y (λ _ → n) (λ _ → a)))
  nested-normalize X Y n a =
    cong (subst (EM ℤ/2) (∑RP∞'const X (double n)))
      (constant-S-transport X (∑RP∞'const Y n) (S Y (λ _ → n) (λ _ → a)))
    ∙ sym (substComposite (EM ℤ/2)
        (cong (λ k → ∑RP∞' X (λ _ → k)) (∑RP∞'const Y n))
        (∑RP∞'const X (double n)) _)

  RPpower-master : (X Y : RP∞' ℓ-zero) (n : ℕ) (a : EM ℤ/2 n)
    → RPpower X (double n) (RPpower Y n a) ≡ RPpower Y (double n) (RPpower X n a)
  RPpower-master X Y n a = nested-normalize X Y n a
    ∙ cong (subst (EM ℤ/2) (nested-degree X Y n))
        (S-MasterTheorem X Y (λ _ _ → n) (λ _ _ → a))
    ∙ sym (substComposite (EM ℤ/2) (∑RP∞'Fubini X Y (λ _ _ → n)) (nested-degree X Y n) _)
    ∙ cong (λ p → subst (EM ℤ/2) p
        (S Y (λ _ → ∑RP∞' X (λ _ → n)) (λ _ → S X (λ _ → n) (λ _ → a))))
        (isSetℕ _ _ (∑RP∞'Fubini X Y (λ _ _ → n) ∙ nested-degree X Y n) (nested-degree Y X n))
    ∙ sym (nested-normalize Y X n a)

  -- Actual normalized total powers commute in the two universal degree-one
  -- parameters. This is obtained from the source's generalized master
  -- theorem by checked degree transports; it is not an Adem-law input.
  power-master : (n : ℕ) (a : EM ℤ/2 n) (t u : EM ℤ/2 1)
    → power (double n) (power n a t) u ≡ power (double n) (power n a u) t
  power-master n a t u = power-source (double n) (power n a t) u
    ∙ cong (RPpower U (double n)) (power-source n a t)
    ∙ RPpower-master U T n a
    ∙ sym (cong (RPpower T (double n)) (power-source n a u))
    ∙ sym (power-source (double n) (power n a u) t)
    where
    T : RP∞' ℓ-zero
    T = EM₁-ℤ/2→RP∞' t
    U : RP∞' ℓ-zero
    U = EM₁-ℤ/2→RP∞' u
