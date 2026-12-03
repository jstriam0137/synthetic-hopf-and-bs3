{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.MooreProjectiveComparison where

-- Compare the degree-two circle attachment with the projective plane.
-- A retraction on the entire 2-cell is not needed: the two maps are
-- literal inverses on the bottom loop, hence detect every degree-one
-- class represented in a groupoid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (S¹; base; loop)
open import Cubical.HITs.S1.Properties using (IsoFunSpaceS¹)
open import Cubical.HITs.RPn.Base using (RP²; point; line; square; RP²Fun; elimSetRP²)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)

twice : S¹ → S¹
twice base = base
twice (loop i) = (loop ∙ loop) i

M = cofib twice

bottom : S¹ → RP²
bottom base = point
bottom (loop i) = line i

private
  bottom-double : (λ _ → point) ≡ (λ x → bottom (twice x))
  bottom-double = isoFunInjective IsoFunSpaceS¹ _ _ (ΣPathP (refl ,
    sym (cong-∙ bottom loop loop ∙ cong (line ∙_) square ∙ rCancel line)))

to-plane : M → RP²
to-plane (inl _) = point
to-plane (inr x) = bottom x
to-plane (push x i) = bottom-double i x

private
  j : S¹ → M
  j = inr
  β = cong j loop
  cone : (λ (_ : S¹) → inl tt) ≡ (λ x → j (twice x))
  cone = funExt (λ x → push x)
  torsion : β ∙ β ≡ refl
  torsion = sym (cong-∙ j loop loop) ∙ subst (λ (h : S¹ → M) → cong h loop ≡ refl) cone refl
  involution : β ≡ sym β
  involution = rUnit β ∙ cong (β ∙_) (sym (rCancel β))
    ∙ assoc β β (sym β) ∙ cong (_∙ sym β) torsion ∙ sym (lUnit (sym β))

from-plane : RP² → M
from-plane = RP²Fun (j base) β involution

on-degree-one : ∀ {ℓ} {G : Type ℓ} → isGroupoid G → (u : RP² → G)
  → (λ x → u (to-plane (from-plane x))) ≡ u
on-degree-one groupoid u = funExt (elimSetRP² (λ x → groupoid _ _) refl (λ i → refl))
