{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.InverseChartMarks where

-- Exact inverse-chart endpoint readings, including all retained gauges.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Polar.JoinMaps as Join

module Construction {V T C X : Type₀} (j : J.join Bool T ≃ C)
  (cap : X ≃ J.join V C) (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b))
  (at : (b : Bool) → j .fst (J.inl b) ≡ node b) where
  module JM = M.Join V
  to-normal : J.join V C ≃ J.join V (J.join Bool T)
  to-normal = Join.map-equiv (idEquiv V) (invEquiv j)
  normal : Bool → J.join V (J.join Bool T)
  normal b = J.inr (J.inl b)
  mark : (b : Bool) → cap .fst (src b) ≡ J.inr (j .fst (J.inl b))
  mark b = raw b ∙ sym (cong J.inr (at b))
  cap-marked : M.Hom src (λ b → J.inr (j .fst (J.inl b)))
  cap-marked = cap , mark
  inverse-marked : M.Hom (λ b → j .fst (J.inl b)) J.inl
  inverse-marked = invEquiv j , λ b → retEq j (J.inl b)
  composed : M.Hom src normal
  composed = M.compose cap-marked (JM.on-equivalence inverse-marked)

  read : (b : Bool) → invEq j (node b) ≡ J.inl b
  read b = cong (invEq j) (sym (at b)) ∙ retEq j (J.inl b)
  literal : M.Hom src normal
  literal = compEquiv cap to-normal , λ b → cong (to-normal .fst) (raw b) ∙ cong J.inr (read b)

  reading : (b : Bool) → composed .snd b ≡ literal .snd b
  reading b = cong (_∙ cong J.inr (retEq j (J.inl b)))
      (congFunct (to-normal .fst) (raw b) (sym (cong J.inr (at b))))
    ∙ sym (assoc (cong (to-normal .fst) (raw b))
      (cong J.inr (cong (invEq j) (sym (at b)))) (cong J.inr (retEq j (J.inl b))))
    ∙ cong (cong (to-normal .fst) (raw b) ∙_)
      (sym (congFunct J.inr (cong (invEq j) (sym (at b))) (retEq j (J.inl b))))

  same : composed ≡ literal
  same = M.functions composed literal (λ _ → refl)
    (λ b → sym (lUnit (literal .snd b)) ∙ sym (reading b))
