{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarOutgoingGaugeSolver where

-- For fixed source and reader faces, the literal outgoing pasting is an
-- equivalence in its common boundary gauge. Its inverse chooses the
-- entire gauge path against a prescribed final face.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.ScalarOutgoingPasting as Scalar

module Pasting {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b : X} {z : Y} (first : a ≡ b)
  (last target : g b ≡ z) (common : g a ≡ z)
  (source : refl ∙ first ≡ first ∙ refl)
  (calibration : refl ∙ last ≡ target) where
  module D = Scalar.Diagram g first last target common
    using (Gauge; Face; assemble; reader)

  tail : refl ∙ (cong g first ∙ last) ≡ (cong g first ∙ refl) ∙ target
  tail = assoc refl (cong g first) last
    ∙ cong (_∙ last) (sym (congFunct g refl first))
    ∙ cong (λ p → cong g p ∙ last) source
    ∙ cong (_∙ last) (congFunct g first refl)
    ∙ sym (assoc (cong g first) refl last)
    ∙ cong (cong g first ∙_) (D.reader calibration)
    ∙ assoc (cong g first) refl target

  assemble-factor : (gauge : D.Gauge)
    → D.assemble gauge source calibration ≡ cong (refl ∙_) (sym gauge) ∙ tail
  assemble-factor gauge = refl

  equivalence : D.Gauge ≃ D.Face
  equivalence = compEquiv (isoToEquiv symIso)
    (compEquiv (congEquiv (compPathlEquiv refl)) (compPathrEquiv tail))

  formula : (gauge : D.Gauge)
    → equivFun equivalence gauge ≡ D.assemble gauge source calibration
  formula gauge = refl

  solve : D.Face → D.Gauge
  solve = invEq equivalence

  solve-law : (face : D.Face)
    → D.assemble (solve face) source calibration ≡ face
  solve-law = secEq equivalence
