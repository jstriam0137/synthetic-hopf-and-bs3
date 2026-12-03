{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderOrientedTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.OrientedCutoffSecondarySquares as Squares
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Third
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Cut
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Hom
import HopfInvariantOne.Continuation.ReaderLoopedTower as Pull
import HopfInvariantOne.Continuation.ReaderOrientedThirdTrack as Track
import HopfInvariantOne.Continuation.ReaderPackedSixSquare as Tower
import HopfInvariantOne.Continuation.ReaderPackedSixMap as Map

module At (r w : ℕ) (room : w ≤ 53 + r) (within : 17 ≤ w) where
  private
    small = ≤-trans within room
    old-room : 17 ≤ 53
    old-room = 36 , refl
    range = G.canonical
    module C = Orient.At r w room within using (Base; High; orientation; module O; module Given)
    module S = Sphere.Window.At 53 17 old-room 5 using (X; first)
    module T = Sphere.Window.At (53 + r) 17 small 5 using (X; first)
    module P = Pull.Window 53 r 17 17 old-room small ≤-refl range using (grade; module Row)
    module R = Cut.Window 53 17 17 old-room ≤-refl range using (module Row)
    module D = Hom.Window 53 17 17 old-room ≤-refl range using (module Triple)
  module On (old : C.Base) (wide : C.High) (joint : C.Given.Joint old wide) where
    private
      W : Stages.Window.Tower 53 17 old-room 6 S.X
      W = S.first , old
      V : Stages.Window.Tower (53 + r) 17 small 6 T.X
      V = T.first , joint .fst
      m = C.Given.looped-arm old wide joint
      m₁ = m .snd .snd
      m₂ = m₁ .snd .snd
      m₃ = m₂ .snd .snd
      module A = Rows.Window.On 52 17 old-room range W using (module Comparison; module Chosen)
      module B = Rows.Window.On (52 + r) 17 small range V using (module Comparison; module Chosen)
      module K = Map.At.On 53 r 17 17 old-room small ≤-refl W V C.O.sphere-map m 17 using (map; module Read)
      module E = K.Read (Wang.At.Target 0) using (Read; compose)
      module G′ = Squares.At.On r w room within old wide joint 70 using (old-target)
    module From (choice : A.Comparison.Comparison) (choice′ : B.Comparison.Comparison) where
      private
        module L = A.Chosen choice using (v2; v3; v4; v3-computes; law2; law3)
        module R′ = B.Chosen choice′ using (v2; v3; v4; v3-computes; law2; law3)
        module Ht = Track.At.On.From r w room within old wide joint choice choice′ using (Track; choose)
        module O = Tower.At.On.From 52 r 17 17 old-room small ≤-refl range W V C.O.sphere-map m choice choice′ using (module With)
        module T₀ = Third.Window.On.Chosen 52 17 old-room range W choice using (read)
        module T₁ = Third.Window.On.Chosen (52 + r) 17 small range V choice′ using (read)
        module With (δ : Ht.Track) where
          private module N = O.With (δ .fst) (δ .snd .fst) (δ .snd .snd) 17 ≤-refl using (square)
          square : T₀.read 17 ≤-refl ≡ compGroupHom K.map (T₁.read 17 ≤-refl)
          square = cong (T₀.read 17) (isProp≤ ≤-refl (≤-trans ≤-refl ≤-refl))
            ∙ N.square
        erased : T₀.read 17 ≤-refl ≡ compGroupHom K.map (T₁.read 17 ≤-refl)
        erased = PT.rec (isSetGroupHom _ _) With.square Ht.choose
      old-target = T₀.read 17 ≤-refl
      mid-target : E.Read (r + 70)
      mid-target = subst E.Read (Map.target-degree 53 r 17) (T₁.read 17 ≤-refl)
      abstract
        target-square : old-target ≡ compGroupHom G′.old-target mid-target
        target-square = erased ∙ E.compose (Map.target-degree 53 r 17) (T₁.read 17 ≤-refl)
