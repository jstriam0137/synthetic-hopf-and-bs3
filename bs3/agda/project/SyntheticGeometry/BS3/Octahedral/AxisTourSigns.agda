{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisTourSigns where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; not≢const; if_then_else_; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt*)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Octahedral.AxisPolygonPeriod as P
import SyntheticGeometry.BS3.Octahedral.AxisOrientationBits as B
import SyntheticGeometry.BS3.Octahedral.PolygonOrientationFinite as F
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Octahedral.SignReflection as Flip
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Rotations using (positive-frame)
open import SyntheticGeometry.BS3.Octahedral.Action using (antipode)

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open P.Marked U i s using (Corner; Dart; advance; vertex; flip-corner; corner-half-turn;
    flag-bit; frame-distinct; bar)
  opposite : Signs U i
  opposite = Flip.flip U i s
  pole-apart : ¬ (s ≡ opposite)
  pole-apart = Two.Swap.different (Signs U i) (signs-locally U i) s
  abstract
    opposite-bit : (z : Dart) → B.Marked.flag-bit U i opposite z ≡ not (flag-bit z)
    opposite-bit (u , j) = PT.rec (isSetBool _ _) at (W.Facts.inhabited U)
      where
      at : (t : T.carrier U) → B.Marked.flag-bit U i opposite (u , j) ≡ not (flag-bit (u , j))
      at t = sym (W.Marked.Frame.orientation-at U (fst opposite) (fst (u j)) (fst (u (bar j))) t)
        ∙ cong (λ z → positive-frame z (fst (fst (u j)) t) (fst (fst (u (bar j))) t))
          (Flip.flip-coordinate U t i s)
        ∙ F.orientation-reversed-pole (fst (fst s) t) (fst (fst (u j)) t) (fst (fst (u (bar j))) t)
        ∙ cong (λ b → if b then not (positive-frame (fst (fst s) t)
          (fst (fst (u j)) t) (fst (fst (u (bar j))) t)) else false)
          (frame-distinct t j (u j) (u (bar j)))
        ∙ cong not (W.Marked.Frame.orientation-at U (fst s) (fst (u j)) (fst (u (bar j))) t)

    corner-apart : (x : Corner) → ¬ (flip-corner x ≡ x)
    corner-apart x h = PT.rec Empty.isProp⊥ at (W.Facts.inhabited U)
      where
      at : T.carrier U → Empty.⊥
      at t = not≢const (snd (fst (vertex x) t))
        (sym (cong snd (Flip.flip-coordinate U t (fst (fst x)) (snd x)))
          ∙ cong (λ y → snd (fst (vertex y) t)) h)
    two-steps : (x : Corner) → ¬ (advance (advance x) ≡ x)
    two-steps x h = corner-apart x (sym (corner-half-turn x) ∙ h)
    no-return : (x : Corner) → Count.Avoids advance x 2 (advance x)
    no-return x = (λ h → two-steps x (cong advance h ∙ h)) , two-steps x , tt*
