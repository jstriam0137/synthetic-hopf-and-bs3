{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffOrdinaryReaders where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteFirstMilnorRead as First
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Third
import HopfInvariantOne.Geometry.RestrictedBarTowerPullback as Pull
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Cut
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Hom
import HopfInvariantOne.Geometry.OrdinaryCutoffForwardHomotopy as Choose
import HopfInvariantOne.Continuation.BelowCutoffTowerRead as Tower
import HopfInvariantOne.Comparison.Homology as H

module Window (b w v : ℕ) (room : w ≤ suc b) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    small = ≤-trans fits room
    X = S₊∙ (Build.Window.a (suc b) w room 6)
    module W = Stages.Window (suc b) w room using (Tower)
    module V = Stages.Window (suc b) v small using (Tower)
    module P = Pull.Window (suc b) w v room fits range using (Map; module Row)
    module R = Cut.Window (suc b) w v room fits range using (module Row)
    module D = Hom.Window (suc b) w v room fits range using (module Triple)
    module K = Tower.Window (suc b) w v room fits range using (module At)
  module At (wide : W.Tower 6 X) (narrow : V.Tower 6 X) (m : P.Map 6 wide narrow (idfun∙ X)) where
    private
      module A = Rows.Window.On b w room range wide using (module Comparison; module Chosen)
      module B = Rows.Window.On b v small range narrow using (module Comparison; module Chosen)
      m₁ = m .snd .snd
      m₂ = m₁ .snd .snd
      m₃ = m₂ .snd .snd
    module From (choice : A.Comparison.Comparison) (choice′ : B.Comparison.Comparison) where
      private
        module L = A.Chosen choice using (v0; v1; v2; v3; v4; v1-computes; v3-computes; law0; law1; law2; law3)
        module R′ = B.Chosen choice′ using (v0; v1; v2; v3; v4; v1-computes; v3-computes; law0; law1; law2; law3)
        module Ht = Choose.Window.At.From (suc b) w v room fits range 4 wide narrow m choice choice′ using (Homotopy; choose; initial)
        module One = K.At 2 0 wide narrow (idfun∙ X) m using (map; module From)
        module Three = K.At 0 2 (wide .snd .snd) (narrow .snd .snd) (m₁ .fst) m₂ using (map; module From)
        module I = One.From L.v0 L.v1 L.v2 R′.v0 R′.v1 R′.v2 L.law0 L.law1 R′.law0 R′.law1 using (module With)
        module O = Three.From L.v2 L.v3 L.v4 R′.v2 R′.v3 R′.v4 L.law2 L.law3 R′.law2 R′.law3 using (module With)
        module F = First.Window.On.Chosen b w room range wide choice using (read)
        module F′ = First.Window.On.Chosen b v small range narrow choice′ using (read)
        module T = Third.Window.On.Chosen b w room range wide choice using (read)
        module T′ = Third.Window.On.Chosen b v small range narrow choice′ using (read)
        cut₁ = R.Row.Change.restrict (wide .snd .fst) 1
        pull₁ = P.Row.From.values (wide .snd) (narrow .snd) (m .fst) m₁ 1
        cut₃ = R.Row.Change.restrict (wide .snd .snd .snd .fst) 3
        pull₃ = P.Row.From.values (wide .snd .snd .snd) (narrow .snd .snd .snd) (m₂ .fst) m₃ 3
      module Grade (t : ℕ) (ok : t ≤ v) where
        private
          big = ≤-trans ok fits
          on₁ = H.Induced.onHomologyHom (One.map ((2 + suc b) + t))
          on₃ = H.Induced.onHomologyHom (Three.map (suc b + t))
          module Chosen (δ : Ht.Homotopy) where
            private
              κ₁ = Ht.initial δ
              κ₂ = δ .snd .fst
              κ₃ = δ .snd .snd .snd .fst
              κ₄ = δ .snd .snd .snd .snd .snd .fst
              module I₁ = I.With.Grade κ₁ κ₂ t ok using (natural)
              module I₃ = O.With.Grade κ₃ κ₄ t ok using (natural)
            source : F.read t big ≡ compGroupHom on₁ (F′.read t ok)
            source = I₁.natural (transport (λ a → D.Triple.At.Identity 3 wide 0
              (cut₁ (L.v1-computes (~ a))) (pull₁ (R′.v1-computes (~ a))) κ₁ κ₂) (δ .snd .snd .fst))
            target : T.read t big ≡ compGroupHom on₃ (T′.read t ok)
            target = I₃.natural (transport (λ a → D.Triple.At.Identity 1 (wide .snd .snd) 2
              (cut₃ (L.v3-computes (~ a))) (pull₃ (R′.v3-computes (~ a))) κ₃ κ₄) (δ .snd .snd .snd .snd .snd .snd .fst))
        abstract
          first : F.read t big ≡ compGroupHom on₁ (F′.read t ok)
          first = PT.rec (isSetGroupHom _ _) Chosen.source Ht.choose
          third : T.read t big ≡ compGroupHom on₃ (T′.read t ok)
          third = PT.rec (isSetGroupHom _ _) Chosen.target Ht.choose
