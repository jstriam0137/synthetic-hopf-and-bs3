{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseReduction where

-- The first Steenrod square vanishes on an integral reduction.
-- The nullhomotopy is specified, including its value on the sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)

private module PointwiseCircle where
  -- A based nullhomotopy of the pointwise square on a circle.
  open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
  open import Cubical.HITs.S1 using (S¹; base; loop)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left; mul-zero-right)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-top)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import SuspendedProjectiveClass using (K)

  private
    abstract
      constant-loop : {A : Type₀} (f : S¹ → A) (a : A) → ((x : S¹) → f x ≡ a) → cong f loop ≡ refl
      constant-loop f a h = subst (λ u → cong u loop ≡ refl) (sym (funExt h)) refl

      diagonal : {A : Type₀} (p : S¹ → S¹ → A) (a : A) →
        ((x : S¹) → p x base ≡ a) → ((x : S¹) → p base x ≡ a) →
        (x : S¹) → p x x ≡ a
      diagonal p a left right base = left base
      diagonal p a left right (loop i) = fill-square i
        where
        eq : cong₂ p loop loop ≡ refl
        eq = cong₂Funct p loop loop ∙ cong₂ _∙_
          (constant-loop (λ x → p x base) a left)
          (constant-loop (p base) a right) ∙ sym (rUnit refl)
        fill-square : PathP (λ j → p (loop j) (loop j) ≡ a) (left base) (left base)
        fill-square = subst (λ u → PathP (λ j → u j ≡ a) (left base) (left base)) (sym eq)
          (λ _ → left base)

  abstract
    first : (g : S₊∙ 1 →∙ K 1) → Sq⁺∙ 1 1 ∘∙ g ≡ const∙ _ _
    first g = →∙Homogeneous≡ (isHomogeneousEM 2) (funExt λ x → Sq⁺-top 1 (fst g x)
      ∙ diagonal (λ v w → mul 1 1 (fst g v) (fst g w)) (0ₖ 2)
        (λ v → cong (mul 1 1 (fst g v)) (snd g) ∙ mul-zero-right 1 1 _)
        (λ w → cong (λ z → mul 1 1 z (fst g w)) (snd g) ∙ mul-zero-left 1 1 _) x)

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-iso)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
open import SuspendedProjectiveClass using (K; suspend-null)

import SphereReductionDomain

abstract
  sphere : (k : ℕ) (g : S₊∙ (suc k) →∙ K (suc k)) →
    Sq⁺∙ (suc k) 1 ∘∙ g ≡ const∙ _ _
  sphere zero = PointwiseCircle.first
  sphere (suc k) g = cong (Sq⁺∙ (2 + k) 1 ∘∙_) (sym (Iso.sec E g))
    ∙ Sq⁺-cup-suspend (suc k) 1 (Iso.inv E g)
    ∙ suspend-null (suc k + 1) (sphere k (Iso.inv E g))
    where
    E : Iso (S₊∙ (suc k) →∙ K (suc k)) (S₊∙ (2 + k) →∙ K (2 + k))
    E = cup-suspension-iso {A = S₊∙ (suc k)} (suc k)

module At (k : ℕ) where
  open SphereReductionDomain.At k using (Z; i; s)
  abstract
    from-sphere : (n : ℕ) → n ≡ 2 + k → (f : Z →∙ K n) →
      f ∘∙ i ≡ const∙ _ _ → f ≡ const∙ _ _
    from-sphere n p = J (λ n _ → (f : Z →∙ K n) → f ∘∙ i ≡ const∙ _ _ → f ≡ const∙ _ _)
      (λ f e → →∙Homogeneous≡ (isHomogeneousEM _) (funExt (Tr.elim
        (λ x → isOfHLevelPath' (3 + k) (hLevelEM ℤ/2 (2 + k)) _ _)
        (λ x j → fst (e j) x)))) (sym p)

    first : (g : Z →∙ K (suc k)) → Sq⁺∙ (suc k) 1 ∘∙ g ≡ const∙ _ _
    first g = from-sphere (suc k + 1) (+-comm (suc k) 1) (Sq⁺∙ (suc k) 1 ∘∙ g) (→∙Homogeneous≡ (isHomogeneousEM _) (cong fst (sphere k (g ∘∙ i))))

    reduction : Sq⁺∙ (suc k) 1 ∘∙ s ≡ const∙ _ _
    reduction = first s
