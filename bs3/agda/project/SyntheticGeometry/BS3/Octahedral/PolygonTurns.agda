{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.PolygonTurns where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Faces)
open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals using (Oriented; oriented-act)
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as W
import SyntheticGeometry.BS3.TorsorInduction as I

module Facts = I.Facts rotation-group
module AxisEvaluation = Facts.Evaluation (isSetFin {m = 3}) act-axis (λ _ → refl) rotation-axis-product
module VertexEvaluation = Facts.Evaluation (isSet× (isSetFin {m = 3}) isSetBool) act (λ _ → refl) action-product

axis-chart : (U : Base) (t : T.carrier U) → Axes U ≃ Axis
axis-chart = AxisEvaluation.evaluation-equiv
signed-chart : (U : Base) (t : T.carrier U) → Vertices U ≃ Vertex
signed-chart = VertexEvaluation.evaluation-equiv

square-vertex-turn : (U : Base) → Vertices U → Vertices U → Vertices U
square-vertex-turn U p v = (λ t → W.square-next (fst p t) (fst v t)) , λ r t →
  cong₂ W.square-next (snd p r t) (snd v r t) ∙ W.square-equivariant r (fst p t) (fst v t)
hex-vertex-turn : (U : Base) → Faces U → Vertices U → Vertices U
hex-vertex-turn U p v = (λ t → W.hex-next (fst p t) (fst v t)) , λ r t →
  cong₂ W.hex-next (snd p r t) (snd v r t) ∙ W.hex-equivariant r (fst p t) (fst v t)
remaining-axis : (U : Base) → Axes U → Axes U → Axes U
remaining-axis U i j = (λ t → W.third (fst i t) (fst j t)) , λ r t →
  cong₂ W.third (snd i r t) (snd j r t) ∙ W.third-equivariant r (fst i t) (fst j t)
axis-cycle : (U : Base) → Faces U → Axes U → Axes U
axis-cycle U p j = (λ t → W.hex-axis (fst p t) (fst j t)) , λ r t →
  cong₂ W.hex-axis (snd p r t) (snd j r t) ∙ W.hex-axis-equivariant r (fst p t) (fst j t)

eq-fin-reflexive : (n : _) (j : Fin n) → eq-fin n j j ≡ true
eq-fin-reflexive zero ()
eq-fin-reflexive (suc n) fzero = refl
eq-fin-reflexive (suc n) (fsuc j) = eq-fin-reflexive n j

module Marked (U : Base) where
  axis-apart : (i : Axes U) (j : S.OtherAxis (Axes U) i) (t : T.carrier U)
    → ¬ (fst i t ≡ fst (fst j) t)
  axis-apart i j t p = snd j (sym (invEq (congEquiv (axis-chart U t)) p))

  third-apart : (i j : Axis) → ¬ (i ≡ j) → ¬ (W.third i j ≡ i)
  third-apart i j n p = n (eq-fin-sound 3 i j
    (sym (W.third-first i j) ∙ cong (λ x → eq-fin 3 x i) p ∙ eq-fin-reflexive 3 i))

  complement : (i : Axes U) → S.OtherAxis (Axes U) i → S.OtherAxis (Axes U) i
  complement i j = remaining-axis U i (fst j) , λ p →
    PT.rec Empty.isProp⊥ (λ t → third-apart (fst i t) (fst (fst j) t)
      (axis-apart i j t) (cong (λ a → fst a t) p)) (Facts.inhabited U)

  abstract
    complement-squared : (i : Axes U) (j : S.OtherAxis (Axes U) i)
      → complement i (complement i j) ≡ j
    complement-squared i j = Σ≡Prop (λ _ → isProp¬ _)
      (Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetFin _ _) (funExt λ t → W.third-square (fst i t) (fst (fst j) t)))

    complement-apart : (i : Axes U) (j : S.OtherAxis (Axes U) i) → ¬ (complement i j ≡ j)
    complement-apart i j p = PT.rec Empty.isProp⊥ (λ t → axis-apart i j t
      (eq-fin-sound 3 (fst i t) (fst (fst j) t)
        (sym (W.third-second (fst i t) (fst (fst j) t))
          ∙ cong (λ x → eq-fin 3 x (fst (fst j) t)) (cong (λ a → fst (fst a) t) p)
          ∙ eq-fin-reflexive 3 (fst (fst j) t)))) (Facts.inhabited U)

  module Frame (u v w : Vertices U) where
    value-at : T.carrier U → Bool
    value-at t = positive-frame (fst u t) (fst v t) (fst w t)
    constant : (q r : T.carrier U) → value-at q ≡ value-at r
    constant q r = sym (preserves-orientation g (fst u q) (fst v q) (fst w q))
      ∙ cong₃ positive-frame (sym (snd u g q)) (sym (snd v g q)) (sym (snd w g q))
      ∙ cong value-at (Facts.reaches U q r)
      where g = Facts.displacement U q r
    module Common = Facts.Constant isSetBool U value-at constant
    abstract
      orientation : Bool
      orientation = Common.value
      orientation-at : (t : T.carrier U) → value-at t ≡ orientation
      orientation-at = Common.readback

  abstract
    cycle-free : (p : Faces U) (j : Axes U) → ¬ (axis-cycle U p j ≡ j)
    cycle-free p j h = PT.rec Empty.isProp⊥ (λ t → false≢true
      (sym (W.hex-axis-free (fst p t) (fst j t))
        ∙ cong (λ x → eq-fin 3 x (fst j t)) (cong (λ a → fst a t) h)
        ∙ eq-fin-reflexive 3 (fst j t))) (Facts.inhabited U)

    cycle-three : (p : Faces U) (j : Axes U) → axis-cycle U p (axis-cycle U p (axis-cycle U p j)) ≡ j
    cycle-three p j = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetFin _ _)
      (funExt λ t → W.hex-axis-three (fst p t) (fst j t))

  cycle-other : (p : Faces U) (j : Axes U) → S.OtherAxis (Axes U) j
  cycle-other p j = axis-cycle U p j , cycle-free p j

  cycle-third : (p : Faces U) (j : Axes U)
    → fst (complement j (cycle-other p j)) ≡ axis-cycle U p (axis-cycle U p j)
  cycle-third p j = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetFin _ _)
    (funExt λ t → W.hex-axis-third (fst p t) (fst j t))
