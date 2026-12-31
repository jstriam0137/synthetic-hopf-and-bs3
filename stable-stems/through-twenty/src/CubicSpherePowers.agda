{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CubicSpherePowers where

-- An exponent-three law on loops induces the same exponent
-- on every positive-degree homotopy group of the loop space.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Path using (compPathl-isEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.HSpace using (HSpace; LeftInvHSpace)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import PointwiseSpherePowers using (module Powers)
open import TernaryBottomTest using (Cubic)

module On (Y : Pointed₀) (k : Cubic Y) where
  private
    right : {y : typ Y} (p : pt Y ≡ y) → p ∙ refl ≡ p
    right = J (λ y p → p ∙ refl ≡ p) (sym (lUnit (refl {x = pt Y})))

    loops : HSpace (Ω Y)
    HSpace.μ loops = _∙_
    HSpace.μₗ loops p = sym (lUnit p)
    HSpace.μᵣ loops = right
    HSpace.μₗᵣ loops = sym (JRefl (λ y p → p ∙ refl ≡ p) (sym (lUnit (refl {x = pt Y}))))

    left : LeftInvHSpace loops
    LeftInvHSpace.μ-equiv left p = compPathl-isEquiv p
  module At (n : ℕ) where
    module R = Powers (Ω Y) n loops left
    G = π'Gr n (Ω Y)
    module V = GroupStr (snd G)

    abstract
      period : (x : fst G) → pos 3 ℤ[ G ]· x ≡ V.1g
      period = S.elim (λ _ → S.isSetPathImplicit) λ u →
        sym (R.pointwisePower-class 3 u) ∙ cong S.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ a →
            cong (fst u a ∙_) (cong (fst u a ∙_) (sym (rUnit _))) ∙ k (fst u a)))

      cancel : (x : fst G) → pos 2 ℤ[ G ]· x ≡ V.1g → x ≡ V.1g
      cancel x p = sym (V.·IdR _) ∙ cong (x V.·_) (sym p) ∙ period x

      twice : (x : fst G) → pos 2 ℤ[ G ]· V.inv x ≡ x
      twice x = GroupTheory.invUniqueR G (period (V.inv x))
        ∙ GroupTheory.invInv G _
