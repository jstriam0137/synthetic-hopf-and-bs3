{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderTargetInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.OrientedCutoffSecondarySquares as Win
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteThirdMilnorReadInjection as Inject
import HopfInvariantOne.Continuation.ReaderOrientedTarget as Square

module At (r w : ℕ) (room : w ≤ 53 + r) (within : 17 ≤ w) where
  private
    small = ≤-trans within room
    old-room : 17 ≤ 53
    old-room = 36 , refl
    module C = Orient.At r w room within using (Base; High; module Given)
    module S = Sphere.Window.At 53 17 old-room 5 using (X; first)
    module T = Sphere.Window.At (53 + r) 17 small 5 using (X; first)
  module On (old : C.Base) (wide : C.High) (joint : C.Given.Joint old wide) where
    private
      W : Stages.Window.Tower 53 17 old-room 6 S.X
      W = S.first , old
      V : Stages.Window.Tower (53 + r) 17 small 6 T.X
      V = T.first , joint .fst
      module A = Rows.Window.On.Comparison 52 17 old-room G.canonical W using (Comparison; comparison)
      module B = Rows.Window.On.Comparison (52 + r) 17 small G.canonical V using (Comparison; comparison)
      module M = Win.At.On r w room within old wide joint 70 using (old-target)
      module K = Square.At.On r w room within old wide joint using (module From)
      chosen : (a : A.Comparison) (b : B.Comparison) → isInjective M.old-target
      chosen a b x h = Inject.Window.On.Chosen.injective 52 17 old-room G.canonical W a 17 ≤-refl x
        (cong (λ u → u .fst x) (K.From.target-square a b) ∙ cong (K.From.mid-target a b .fst) h
          ∙ IsGroupHom.pres1 (K.From.mid-target a b .snd))
    abstract
      injective : isInjective M.old-target
      injective = PT.rec (isPropIsInjective M.old-target)
        (λ a → PT.rec (isPropIsInjective M.old-target) (chosen a) B.comparison) A.comparison
