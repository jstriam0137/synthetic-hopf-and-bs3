{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.InverseChartRelabelling where

-- Change the inner sign labels of the literal inverse chart.  Both
-- chosen inverse endpoint paths are transported with the equivalence;
-- no replacement of these paths by pointwise endpoint equalities occurs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.JoinMaps as Join
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Polar.InverseChartMarks as Inverse
import SyntheticGeometry.BS3.Polar.MixedMarkedComparison as Mixed

change-chart : {T U C : Type₀} → T ≃ U → J.join Bool T ≃ C → J.join Bool U ≃ C
change-chart e j = compEquiv (Join.map-equiv (idEquiv Bool) (invEquiv e)) j

module Fixed {V C X : Type₀} (cap : X ≃ J.join V C)
  (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b)) where

  Statement : {T U : Type₀} → T ≃ U → Type₀
  Statement {T} e = (j : J.join Bool T ≃ C)
    (at : (b : Bool) → j .fst (J.inl b) ≡ node b)
    → Inverse.Construction.literal (change-chart e j) cap src node raw at
      ≡ M.compose (Inverse.Construction.literal j cap src node raw at) (Mixed.relabel e)

  private
    at-identity : (T : Type₀) → Statement (idEquiv T)
    at-identity T j at = identifies ∙ sym
      (cong (M.compose literal) (Mixed.relabel-id {A = V} {U = T}) ∙ Mixed.right-unit literal)
      where
      literal = Inverse.Construction.literal j cap src node raw at
      chart-path : change-chart (idEquiv T) j ≡ j
      chart-path = Σ≡Prop (λ f → isPropIsEquiv f)
        (funExt (λ q → cong (j .fst) (Join.map-id q)))
      identifies : Inverse.Construction.literal (change-chart (idEquiv T) j) cap src node raw at ≡ literal
      identifies i = Inverse.Construction.literal (chart-path i) cap src node raw at

  comparison : {T U : Type₀} (e : T ≃ U) → Statement e
  comparison {U = U} e = EquivJ (λ T e → Statement e) (at-identity U) e

literal-relabel : {V T U C X : Type₀} (e : T ≃ U) (j : J.join Bool T ≃ C)
  (cap : X ≃ J.join V C) (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b))
  (at : (b : Bool) → j .fst (J.inl b) ≡ node b)
  → Inverse.Construction.literal (change-chart e j) cap src node raw at
    ≡ M.compose (Inverse.Construction.literal j cap src node raw at) (Mixed.relabel e)
literal-relabel e j cap src node raw at = Fixed.comparison cap src node raw e j at
