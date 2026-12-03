{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderPackedSixSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Homotopy.Loopspace using (Ω^_)
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Third
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Cut
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Hom
import HopfInvariantOne.Continuation.ReaderLoopedTower as Pull
import HopfInvariantOne.Continuation.ReaderTowerTransfer as Tower
import HopfInvariantOne.Continuation.ReaderPackedSixMap as Map

module At (b r w v : ℕ) (room : w ≤ suc b) (small : v ≤ suc (b + r)) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    X = S₊∙ (Build.Window.a (suc b) w room 6)
    Y = S₊∙ (Build.Window.a (suc (b + r)) v small 6)
    module P = Pull.Window (suc b) r w v room small fits range using (Map; grade; module Row)
    module R = Cut.Window (suc b) w v room fits range using (module Row)
    module D = Hom.Window (suc b) w v room fits range using (module Triple)
  module On (W : Stages.Window.Tower (suc b) w room 6 X) (V : Stages.Window.Tower (suc (b + r)) v small 6 Y)
    (u : X →∙ (Ω^ r) Y) (m : P.Map 6 W V u) where
    private
      m₁ = m .snd .snd
      m₂ = m₁ .snd .snd
      m₃ = m₂ .snd .snd
      module A = Rows.Window.On b w room range W using (module Comparison; module Chosen)
      module B = Rows.Window.On (b + r) v small range V using (module Comparison; module Chosen)
    module From (choice : A.Comparison.Comparison) (choice′ : B.Comparison.Comparison) where
      private
        module L = A.Chosen choice using (v2; v3; v4; law2; law3)
        module R′ = B.Chosen choice′ using (v2; v3; v4; law2; law3)
        module O = Tower.Window.At.From (suc b) r w v room small fits range 0 2
          (W .snd .snd) (V .snd .snd) (m₁ .fst) m₂ L.v2 L.v3 L.v4 R′.v2 R′.v3 R′.v4 L.law2 L.law3 R′.law2 R′.law3 using (module With)
        module T₀ = Third.Window.On.Chosen b w room range W choice using (read)
        module T₁ = Third.Window.On.Chosen (b + r) v small range V choice′ using (read)
        cut₃ = R.Row.Change.restrict (W .snd .snd .snd .fst) 3 L.v3
        pull₃ = P.Row.From.values (W .snd .snd .snd) (V .snd .snd .snd) (m₂ .fst) m₃ 3 R′.v3
      module With (κ : R.Row.In.Values (W .snd .snd .snd .fst) 2)
        (η : R.Row.In.Values (W .snd .snd .snd .snd .fst) 3)
        (track : D.Triple.At.Identity 1 (W .snd .snd) 2 cut₃ pull₃ κ η)
        (t : ℕ) (ok : t ≤ v) where
        private
          module N = O.With.Grade κ η t ok using (square)
          module K = Map.At.On (suc b) r w v room small fits W V u m t using (map; transfer; transfer-map; transfer-action)
          degree : r + suc (suc b + t) ≡ suc (suc (b + r) + t)
          degree = +-assoc r (2 + b) t ∙ cong (_+ t) (P.grade 0)
        abstract
          square : T₀.read t (≤-trans ok fits) ≡ compGroupHom K.map (T₁.read t ok)
          square = N.square (K.transfer degree) (λ x → sym (K.transfer-action degree x)) track
            ∙ cong (λ z → compGroupHom z (T₁.read t ok)) (K.transfer-map degree)
