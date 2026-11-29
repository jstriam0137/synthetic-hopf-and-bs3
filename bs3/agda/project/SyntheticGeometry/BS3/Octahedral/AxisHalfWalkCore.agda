{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisHalfWalkCore where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Relation.Nullary using (isProp¬)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as G
import SyntheticGeometry.BS3.Cellular.GraphFamily as GF
import SyntheticGeometry.BS3.Cellular.DirectedNaturality as N
import SyntheticGeometry.BS3.Cellular.DirectedOpposite as O
import SyntheticGeometry.BS3.Cellular.PolygonWalk as W
import SyntheticGeometry.BS3.Cellular.PolygonAdvance as Advance
import SyntheticGeometry.BS3.Octahedral.AxisPolygonPeriod as P
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as A
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.SignReflection as Flip
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set)

import SyntheticGeometry.BS3.Octahedral.AxisHalfWalkLabels as Labels

module Marked (U : Base) (i : Axes U) (s : Signs U i) where
  open Labels.Marked U i s public

  module Opposite = O.Opposite set-corner set-side system unique
    corner-reflection side-reflection dart-reflection (λ _ → refl) (λ _ → refl)
  module Old = Advance.Advance Node (isSet⊎ set-corner set-side) Directed.next
  step-agrees : (x : Node) → Opposite.C.next x ≡ Directed.next x
  step-agrees (inl x) = refl
  step-agrees (inr u) = refl
  iterate-agrees : (n : ℕ) (x : Node) → Opposite.Advance.iterate n x ≡ Old.iterate n x
  iterate-agrees zero x = refl
  iterate-agrees (suc n) x = iterate-agrees n (Opposite.C.next x)
    ∙ cong (Old.iterate n) (step-agrees x)
  period : (x : Node) → Opposite.Advance.iterate 4 x ≡ Opposite.h x
  period x = iterate-agrees 4 x ∙ square-node-half x
  module Half = Opposite.Period 4 period
  module C = N.System.Chart system

