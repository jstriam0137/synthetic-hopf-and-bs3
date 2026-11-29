{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.MixedMarkedAdapters where

-- The physical mixed cap charts contain a single coordinate join map.
-- Composing the retained literal marked inverse chart with the abstract
-- mixed chart inserts one further identity join map.  This adapter
-- removes it while retaining both complete endpoint rays.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.JoinMaps as Join
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Polar.InverseChartMarks as Inverse
import SyntheticGeometry.BS3.Polar.MixedMarkedComparison as Mixed
import SyntheticGeometry.BS3.Physical.MixedAngularCharts as Physical

module Construction {V T C X Y : Type₀} (j : J.join Bool T ≃ C)
  (cap : X ≃ J.join V C) (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b))
  (at : (b : Bool) → j .fst (J.inl b) ≡ node b)
  (change : J.join Bool (J.join V T) ≃ Y) where
  module I = Inverse.Construction j cap src node raw at using (literal; to-normal; read; normal)

  chart : J.join V C → Y
  chart z = change .fst (Join.twist .fst (J.join→ (λ v → v) (invEq j) z))
  outer : J.join Bool T → Y
  outer z = change .fst (Join.twist .fst (J.inr z))

  mixed : M.Hom I.normal (λ b → change .fst (J.inl b))
  mixed = compEquiv (Join.map-equiv (idEquiv V) (idEquiv (J.join Bool T)))
    (compEquiv Join.twist change) , λ _ → refl

  exact : M.Hom src (λ b → change .fst (J.inl b))
  exact .fst = compEquiv cap (compEquiv I.to-normal (compEquiv Join.twist change))
  exact .snd b = cong chart (raw b) ∙ cong outer (I.read b)

  private
    F : J.join V (J.join Bool T) → Y
    F z = change .fst (Join.twist .fst z)
    left : J.join V C → Y
    left z = mixed .fst .fst (I.to-normal .fst z)
    remove-id : (z : J.join V C) → left z ≡ chart z
    remove-id z = cong F (Join.map-id (I.to-normal .fst z))

    beta : (b : Bool)
      → remove-id (cap .fst (src b)) ∙ exact .snd b
        ≡ M.compose I.literal mixed .snd b
    beta b = assoc (remove-id (cap .fst (src b))) (cong chart (raw b)) (cong outer (I.read b))
      ∙ cong (_∙ cong outer (I.read b))
        (sym (Square→compPath (λ i h → remove-id (raw b i) h))
          ∙ sym (rUnit (cong left (raw b))))
      ∙ sym (congFunct (mixed .fst .fst)
        (cong (I.to-normal .fst) (raw b)) (cong J.inr (I.read b)))
      ∙ rUnit (cong (mixed .fst .fst) (I.literal .snd b))

  adapter : M.compose I.literal mixed ≡ exact
  adapter = M.functions _ _ (λ x → remove-id (cap .fst x)) beta

module Axis {A D C X : Type₀} (j : J.join Bool A ≃ C)
  (cap : X ≃ J.join A C) (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b))
  (at : (b : Bool) → j .fst (J.inl b) ≡ node b) (e : A ≃ D) where
  module G = Construction j cap src node raw at
    (Join.map-equiv (idEquiv Bool) (Join.map-equiv (idEquiv A) e))
    using (exact; adapter; outer)
  open G public using (exact; outer)

  adapter : M.compose (Inverse.Construction.literal j cap src node raw at) (Mixed.axis e) ≡ exact
  adapter = G.adapter
  chart-readback : (x : X)
    → exact .fst .fst x ≡ Physical.Axis.chart {N = Bool} {A = A} e (invEq j) (cap .fst x)
  chart-readback x = refl
  mark-readback : (b : Bool)
    → exact .snd b ≡ cong (Physical.Axis.chart {N = Bool} {A = A} e (invEq j)) (raw b)
      ∙ cong outer (cong (invEq j) (sym (at b)) ∙ retEq j (J.inl b))
  mark-readback b = refl

module Diagonal {A D C X : Type₀} (j : J.join Bool A ≃ C)
  (cap : X ≃ J.join D C) (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b))
  (at : (b : Bool) → j .fst (J.inl b) ≡ node b) where
  module G = Construction j cap src node raw at
    (Join.map-equiv (idEquiv Bool) (isoToEquiv (J.join-comm {A = D} {B = A})))
    using (exact; adapter; outer)
  open G public using (exact; outer)

  adapter : M.compose (Inverse.Construction.literal j cap src node raw at)
    (Mixed.diagonal {A = D} {U = A}) ≡ exact
  adapter = G.adapter
  chart-readback : (x : X)
    → exact .fst .fst x ≡ Physical.Diagonal.chart {N = Bool} {A = A} {D = D} (invEq j) (cap .fst x)
  chart-readback x = refl
  mark-readback : (b : Bool)
    → exact .snd b ≡ cong (Physical.Diagonal.chart {N = Bool} {A = A} {D = D} (invEq j)) (raw b)
      ∙ cong outer (cong (invEq j) (sym (at b)) ∙ retEq j (J.inl b))
  mark-readback b = refl
