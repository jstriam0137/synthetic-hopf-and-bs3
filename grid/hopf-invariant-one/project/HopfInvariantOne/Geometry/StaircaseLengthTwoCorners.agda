{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseLengthTwoCorners where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Nat

import HopfInvariantOne.Geometry.StaircaseDoubleTailProjection as Tail

-- Compare two successive filtration increments on the literal staircase.
-- The outer length-two arms meet through the middle vertex, using both
-- of the named length-one pushout glues and the square of the grid.
module At (grid : Stair.Grid ℓ-zero) (i j : ℕ) where
  private
    module S = Stair.Construction grid using (Stair; first; tail; glue)
    module D = Down.Construction grid using (step; step-tail; step-first)
    open Stair.Grid grid renaming (horizontal to h; vertical to v)
    i₁ = suc i
    i₂ = suc i₁
    j₁ = suc j
    j₂ = suc j₁
    f = h i j₂
    g = h i₁ j₂
    t = v i₂ j₁
    s = v i₂ j
    z = h i₁ j₁
    m = v i₁ j₁
    l = S.first 2 i j
    a = S.tail 1 i j
    b = S.tail 0 i₁ j
    c = S.first 1 i₁ j
    r = a ∘∙ b
  horizontal = f ∘∙ g
  vertical = s ∘∙ t
  private
    middle-cross : (c ∘∙ m) ∘∙ g ≡ b ∘∙ vertical
    middle-cross = ∘∙-assoc c m g ∙ cong (c ∘∙_) (sym (square i₁ j₁))
      ∙ sym (∘∙-assoc c z t) ∙ cong (_∘∙ t) (S.glue 0 i₁ j)
      ∙ cong (λ k → (b ∘∙ k) ∘∙ t) (∘∙-idʳ s) ∙ ∘∙-assoc b s t
  outer-word : l ∘∙ horizontal ≡ r ∘∙ vertical
  outer-word = sym (∘∙-assoc l f g) ∙ cong (_∘∙ g) (S.glue 1 i j)
    ∙ ∘∙-assoc a (c ∘∙ m) g ∙ cong (a ∘∙_) middle-cross ∙ sym (∘∙-assoc a b vertical)
  abstract
    outer-glue : l ∘∙ horizontal ≡ r ∘∙ vertical
    outer-glue = outer-word
    outer-unfold : outer-glue ≡ outer-word
    outer-unfold = refl
  module L = P.Universal horizontal vertical using (P; left; right; glue; rec)
  private module N = Nat.Construction horizontal vertical using (rec-left; rec-right)
  cocone : P.Cocone horizontal vertical (S.Stair 2 i j)
  cocone = l , r , outer-glue
  middle = L.rec (S.Stair 2 i j) cocone
  corner = L.right ∘∙ vertical
  top = S.tail 3 i j ∘∙ (S.tail 2 i₁ j ∘∙ S.first 2 i₂ j)
  drop = D.step 2 i j ∘∙ D.step 3 i j
  private
    module Projection = Tail.At.At grid j using (through)
    open Projection
    face = a ∘∙ (b ∘∙ S.first 0 i₂ j)
    top-square : drop ∘∙ top ≡ r ∘∙ vertical
    top-square = ∘∙-assoc (D.step 2 i j) (D.step 3 i j) top
      ∙ cong (D.step 2 i j ∘∙_) (through 1 i)
      ∙ sym (∘∙-assoc (D.step 2 i j) (S.tail 2 i j ∘∙ (S.tail 1 i₁ j ∘∙ S.first 1 i₂ j)) t)
      ∙ cong (_∘∙ t) (through 0 i) ∙ ∘∙-assoc face s t
      ∙ cong (λ k → (a ∘∙ k) ∘∙ vertical) (∘∙-idˡ b)
  left-vertex = l
  right-vertex = r
  drop-vertex : drop ∘∙ top ≡ right-vertex ∘∙ vertical
  drop-vertex = top-square
  abstract
    top-commutes : middle ∘∙ corner ≡ drop ∘∙ top
    top-commutes = sym (∘∙-assoc middle L.right vertical)
      ∙ cong (_∘∙ vertical) (N.rec-right (S.Stair 2 i j) cocone) ∙ sym top-square
