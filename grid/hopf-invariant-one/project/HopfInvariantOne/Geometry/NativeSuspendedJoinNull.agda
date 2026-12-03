{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NativeSuspendedJoinNull where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inr)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.StaircaseLengthTwoCorners as Corner
import HopfInvariantOne.Geometry.StaircaseLengthTwoAttachment as Lower
import HopfInvariantOne.Geometry.StrictLongSmashAttachmentArms as Span
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Fine
import HopfInvariantOne.Geometry.StaircaseOuterProductVertex as Faces
import HopfInvariantOne.Geometry.SuspendedJoinProductPointTest as Join
open import HopfInvariantOne.Geometry.StaircaseProductVertexFaces using (flat)

-- The suspension-smash product of the two long relative fibers has
-- an actual null after both native downward steps. Only the product
-- locus enters the suspended join, so its known pushout glues give
-- this full pointed null with no connectivity or truncation bound.
module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) (i j : ℕ) where
  private
    grid = Grid.smashGrid X Y f g
    module T = Stair.Construction grid using (Stair)
    module L = Lower.At grid i j using (projection)
    module C = Corner.At grid i j using (left-vertex; right-vertex; outer-glue)
    module U = Fine.At X Y f g i j using (module N; cocone; middle)
    module B = Span.Chain (f i) (f (suc i)) (g j) (g (suc j)) using (module E; bottom)
    module S = B.E.S
    i₂ = suc (suc i)
    j₂ = suc (suc j)
    root = T.Stair 0 i j
    module J = Join.At (X i₂) (Y j₂) (B.E.ff .fst) (B.E.gg .fst)
    strict = B.bottom ∘∙ U.N.J.attachment
    native = L.projection ∘∙ U.middle
    module M = J.Along root strict native (λ x y → refl) (λ x y → refl)
    module Axis (x : typ (X i₂)) (y : typ (Y j₂)) where
      z : typ (Stair.Grid.D grid i₂ j₂)
      z = inr (x , y)
      ev = λ (k : Stair.Grid.D grid i₂ j₂ →∙ T.Stair 2 i j) → L.projection .fst (k .fst z)
      p = ∘∙-assoc C.right-vertex B.E.left S.vertical-before
      q = cong (C.right-vertex ∘∙_) B.E.vertical
      r = sym C.outer-glue
      s = cong (C.left-vertex ∘∙_) (sym B.E.horizontal)
      w = sym (∘∙-assoc C.left-vertex B.E.right S.horizontal-before)
      l : cong ev q ≡ refl
      l = cong (cong (λ z → L.projection .fst (C.right-vertex .fst z))) (B.E.vertical-core x y)
      c : cong ev r ≡ refl
      c = cong sym (Faces.At.AtPoint.erases X Y f g i j x y)
      h : cong ev s ≡ refl
      h = cong (λ e → cong (λ z → L.projection .fst (C.left-vertex .fst z)) (sym e)) (B.E.horizontal-core x y)
      contracted : cong (native .fst) (J.core x y) ≡ refl
      contracted = cong-∙ ev p (q ∙ r ∙ s ∙ w) ∙ flat refl (cong-∙ ev q (r ∙ s ∙ w) ∙ flat l
        (cong-∙ ev r (s ∙ w) ∙ flat c (cong-∙ ev s w ∙ flat h refl)))
    rectangle : M.GlueTest
    rectangle x y k t = Axis.contracted x y (~ t) k
    module Hit = M.From rectangle using (null)
  actual = U.middle ∘∙ J.J.actual
  abstract
    null : L.projection ∘∙ actual ≡ const∙ _ root
    null = sym (∘∙-assoc L.projection U.middle J.J.actual)
      ∙ Hit.null (λ v → cong (B.bottom .fst) (U.N.J.suspension-smash-to-relative .fst v .snd) ∙ B.bottom .snd)
  module Relative = Lift.PointedLift L.projection actual null using (pointed-lift; lift-square)
