{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
import HopfInvariantOne.Serre.SmashCornerNulls as Join
import HopfInvariantOne.Geometry.StaircaseLengthTwoCorners as Corner
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Nat
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StrictLongSmashSpan as Rebase

-- Map the actual strict latching object from the suspended relative join
-- directly into the fine staircase.  Its opposite arm order requires
-- the reversed full staircase overlap, including its middle interchange.
module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) (i j : ℕ) where
  private
    grid = Grid.smashGrid X Y f g
    module T = Stair.Construction grid using (Stair)
    module C = Corner.At grid i j using (left-vertex; right-vertex; outer-glue; top; drop; drop-vertex)
    module B = Rebase.Chain (f i) (f (suc i)) (g j) (g (suc j)) using (ff; gg; left; right; vertical; horizontal; module S)
    X₂ = X (suc (suc i))
    Y₂ = Y (suc (suc j))
  module N = Join.Construction X₂ Y₂ (B.ff .fst) (B.gg .fst) using (P; Kar; k; module J)
  private
    Z = T.Stair 2 i j
    module A = Nat.Construction B.S.vertical-before B.S.horizontal-before using (rec-left; restrict; restrict-rec)
    left = C.right-vertex ∘∙ B.left
    right = C.left-vertex ∘∙ B.right
    edge : left ∘∙ B.S.vertical-before ≡ right ∘∙ B.S.horizontal-before
    edge = ∘∙-assoc C.right-vertex B.left B.S.vertical-before ∙ cong (C.right-vertex ∘∙_) B.vertical
      ∙ sym C.outer-glue ∙ cong (C.left-vertex ∘∙_) (sym B.horizontal)
      ∙ sym (∘∙-assoc C.left-vertex B.right B.S.horizontal-before)
  cocone : P.Cocone B.S.vertical-before B.S.horizontal-before Z
  cocone = left , right , edge
  middle : N.P →∙ Z
  middle = N.J.U.rec Z cocone
  top = C.top
  abstract
    glues : A.restrict Z middle ≡ cocone
    glues = A.restrict-rec Z cocone
    corner : middle ∘∙ N.k ≡ C.drop ∘∙ top
    corner = sym (∘∙-assoc middle N.J.U.left B.S.vertical-before)
      ∙ cong (_∘∙ B.S.vertical-before) (A.rec-left Z cocone) ∙ ∘∙-assoc C.right-vertex B.left B.S.vertical-before
      ∙ cong (C.right-vertex ∘∙_) B.vertical ∙ sym C.drop-vertex
