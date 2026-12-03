{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderOrientedThirdTrack where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl; isProp≤)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Cut
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Hom
import HopfInvariantOne.Continuation.ReaderLoopedTower as Pull
import HopfInvariantOne.Continuation.ReaderLoopedHomotopy as Htpy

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
    module From (choice : A.Comparison.Comparison) (choice′ : B.Comparison.Comparison) where
      private
        module L = A.Chosen choice using (v2; v3; v4; v3-computes; law2; law3)
        module R′ = B.Chosen choice′ using (v2; v3; v4; v3-computes; law2; law3)
        module Ht = Htpy.At.On 53 r 17 17 old-room small ≤-refl range 4 W V C.orientation m choice choice′ using (Homotopy; choose)
        cut₃ = R.Row.Change.restrict (W .snd .snd .snd .fst) 3
        pull₃ = P.Row.From.values (W .snd .snd .snd) (V .snd .snd .snd) (m₂ .fst) m₃ 3
      Prior = R.Row.In.Values (W .snd .snd .snd .fst) 2
      Next = R.Row.In.Values (W .snd .snd .snd .snd .fst) 3
      Identity : Prior → Next → Type₀
      Identity κ η = D.Triple.At.Identity 1 (W .snd .snd) 2 (cut₃ L.v3) (pull₃ R′.v3) κ η
      Track = Σ[ κ ∈ Prior ] Σ[ η ∈ Next ] Identity κ η
      private
        build : Ht.Homotopy → Track
        build δ = κ , η , transport (λ a → D.Triple.At.Identity 1 (W .snd .snd) 2
          (cut₃ (L.v3-computes (~ a))) (pull₃ (R′.v3-computes (~ a))) κ η) (δ .snd .snd .snd .snd .snd .snd .fst)
          where
          κ : Prior
          κ = δ .snd .snd .snd .fst
          η : Next
          η = δ .snd .snd .snd .snd .snd .fst
      abstract
        choose : PT.∥ Track ∥₁
        choose = PT.map build Ht.choose
