{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.LowerGeometry.PlaneCoordinates where

-- Group coordinates on the actual triple-join projective plane, with
-- the exact detection law for the original two-point-set classifier.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup; ≅Bool)
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.SignDetection

plane-coordinates : (w : Plane) → PT.∥ GroupIso (πGr 0 (Plane , w)) BoolGroup ∥₁
plane-coordinates w = PT.map
  (λ e → invGroupIso (≅Bool (compIso Trunc.setTruncTrunc2Iso (equivToIso e))))
  (plane-group-two w)

module At (w : Plane) where
  sign-reader : πGr 0 (Plane , w) .fst → w .fst ≡ w .fst
  sign-reader = ST.rec (two-point-sets-groupoid _ _) (cong fst)

  sign-equiv : πGr 0 (Plane , w) .fst ≃ (w .fst ≡ w .fst)
  sign-equiv = compEquiv (isoToEquiv Trunc.setTruncTrunc2Iso) (plane-loops-to-signs w)

  sign-readback : (g : πGr 0 (Plane , w) .fst) → sign-equiv .fst g ≡ sign-reader g
  sign-readback = ST.elim (λ _ → isProp→isSet (two-point-sets-groupoid _ _ _ _))
    (λ p → refl)

  module Chosen (e : GroupIso (πGr 0 (Plane , w)) BoolGroup) where
    read : πGr 0 (Plane , w) .fst → Bool
    read = Iso.fun (e .fst)

    unit-detects : (g : πGr 0 (Plane , w) .fst) → read g ≡ true → sign-reader g ≡ refl
    unit-detects g p = cong sign-reader
      (isoFunInjective (e .fst) g ST.∣ refl ∣₂
        (p ∙ sym (IsGroupHom.pres1 (e .snd))))

    sign-detects-unit : (g : πGr 0 (Plane , w) .fst) → sign-reader g ≡ refl → read g ≡ true
    sign-detects-unit g p = cong read
      (isoFunInjective (equivToIso sign-equiv) g ST.∣ refl ∣₂
        (sign-readback g ∙ p ∙ sym (sign-readback ST.∣ refl ∣₂)))
      ∙ IsGroupHom.pres1 (e .snd)

    loop-sign : (p : w ≡ w)
      → (read ST.∣ p ∣₂ ≡ true → cong fst p ≡ refl)
        × (cong fst p ≡ refl → read ST.∣ p ∣₂ ≡ true)
    loop-sign p = unit-detects ST.∣ p ∣₂ , sign-detects-unit ST.∣ p ∣₂
