{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.SignReflection where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; not)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignCoordinates
open import SyntheticGeometry.BS3.Octahedral.Action using (antipode)

flip : (U : Base) (j : Axes U) → Signs U j → Signs U j
flip U j = Two.Swap.flip (Signs U j) (signs-locally U j)
flip-twice : (U : Base) (j : Axes U) (v : Signs U j) → flip U j (flip U j v) ≡ v
flip-twice U j = Two.Swap.involution (Signs U j) (signs-locally U j)

abstract
  flip-coordinate : (U : Base) (t : T.carrier U) (j : Axes U) (v : Signs U j)
    → fst (fst (flip U j v)) t ≡ antipode (fst (fst v) t)
  flip-coordinate U t j v = cong₂ _,_
    (coordinate-axis U t (flip U j v) ∙ sym (coordinate-axis U t v))
    (Two.flip-natural (signs-locally U j) PT.∣ idEquiv Bool ∣₁ (sign-chart U t j) v
      ∙ Two.flip-bool PT.∣ idEquiv Bool ∣₁ (sign-evaluation U t j v))

open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (isSetBool)
open import SyntheticGeometry.BS3.Octahedral.Rotations using (positive-frame)
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Octahedral.AxisPeriodFinite as F

abstract
  orientation-flips-two : (U : Base) (u : Vertices U) (j k : Axes U)
    (v : Signs U j) (w : Signs U k)
    → W.Marked.Frame.orientation U u (fst (flip U j v)) (fst (flip U k w))
      ≡ W.Marked.Frame.orientation U u (fst v) (fst w)
  orientation-flips-two U u j k v w = PT.rec (isSetBool _ _) at (W.Facts.inhabited U)
    where
    at : (t : T.carrier U)
      → W.Marked.Frame.orientation U u (fst (flip U j v)) (fst (flip U k w))
        ≡ W.Marked.Frame.orientation U u (fst v) (fst w)
    at t = sym (W.Marked.Frame.orientation-at U u (fst (flip U j v)) (fst (flip U k w)) t)
      ∙ cong₂ (positive-frame (fst u t)) (flip-coordinate U t j v) (flip-coordinate U t k w)
      ∙ F.negate-frame (fst u t) (fst (fst v) t) (fst (fst w) t)
      ∙ W.Marked.Frame.orientation-at U u (fst v) (fst w) t
