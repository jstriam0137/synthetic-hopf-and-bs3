{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.SignedSphereMarks where

-- The signed south-path and its inverse cancel inside the complete
-- marked chart.  This connects polygon normalization to the physical
-- chart's original two normal readings without changing either map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Physical.HalfWalkReading as Reading

module Construction {T C X : Type₀} (a : C → C) (j : J.join Bool T ≃ C)
  (south : a (j .fst (J.inl true)) ≡ j .fst (J.inl false))
  (cap : X ≃ J.join T C) (src : Bool → X)
  (positive : cap .fst (src true) ≡ J.inr (j .fst (J.inl true)))
  (negative : cap .fst (src false) ≡ J.inr (j .fst (J.inl false))) where
  module JM = M.Join T
  signed-node : Bool → C
  signed-node true = j .fst (J.inl true)
  signed-node false = a (j .fst (J.inl true))
  physical-node : Bool → C
  physical-node b = j .fst (J.inl b)
  normal : Bool → J.join T (J.join Bool T)
  normal b = J.inr (J.inl b)
  signed-cap : M.Hom src (λ b → J.inr (signed-node b))
  signed-cap = cap , λ { true → positive ; false → negative ∙ sym (cong J.inr south) }
  signed-inverse : M.Hom signed-node J.inl
  signed-inverse = invEquiv j , λ
    { true → retEq j (J.inl true)
    ; false → cong (invEq j) south ∙ retEq j (J.inl false)
    }
  physical-cap : M.Hom src (λ b → J.inr (physical-node b))
  physical-cap = cap , λ { true → positive ; false → negative }
  physical-inverse : M.Hom physical-node J.inl
  physical-inverse = invEquiv j , λ b → retEq j (J.inl b)

  signed : M.Hom src normal
  signed = M.compose signed-cap (JM.on-equivalence signed-inverse)
  physical : M.Hom src normal
  physical = M.compose physical-cap (JM.on-equivalence physical-inverse)

  private
    f : J.join T C → J.join T (J.join Bool T)
    f = J.join→ (λ t → t) (invEq j)
    h : f (J.inr (a (j .fst (J.inl true)))) ≡ f (J.inr (j .fst (J.inl false)))
    h = cong J.inr (cong (invEq j) south)
    r : f (J.inr (j .fst (J.inl false))) ≡ J.inr (J.inl false)
    r = cong J.inr (retEq j (J.inl false))
    cancellation : signed .snd false ≡ physical .snd false
    cancellation = cong (_∙ cong J.inr (cong (invEq j) south ∙ retEq j (J.inl false)))
        (congFunct f negative (sym (cong J.inr south)))
      ∙ cong ((cong f negative ∙ sym h) ∙_)
        (congFunct J.inr (cong (invEq j) south) (retEq j (J.inl false)))
      ∙ assoc (cong f negative ∙ sym h) h r
      ∙ cong (_∙ r) (Reading.rejoin (cong f negative) h)

  same : signed ≡ physical
  same = M.functions signed physical (λ _ → refl) λ
    { true → sym (lUnit (physical .snd true))
    ; false → sym (lUnit (physical .snd false)) ∙ sym cancellation
    }
