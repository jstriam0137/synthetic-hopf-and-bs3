{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffTowerRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Bar
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Cov
import HopfInvariantOne.Geometry.FiniteBarRowReader as Reader
import HopfInvariantOne.Geometry.RestrictedBarTowerPullback as Pull
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Cut
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Hom
import HopfInvariantOne.Continuation.BelowCutoffComparedRead as Compare
import HopfInvariantOne.Continuation.BelowCutoffRelativeTriple as Triple
import HopfInvariantOne.Comparison.Homology as H

module Window (b w v : ℕ) (room : w ≤ b) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    small = ≤-trans fits room
    module S = Stages.Window b w room using (Tower)
    module T = Stages.Window b v small using (Tower)
    module W = Bar.Window b w room range using (module Row; module Pair)
    module V = Bar.Window b v small range using (module Row; module Pair)
    module R = Cut.Window b w v room fits range using (module Row; module Pair)
    module P = Pull.Window b w v room fits range using (Map; module Row; module Pair)
    module D = Hom.Window b w v room fits range using (module Triple)
    module C = Cov.Window b w room using (module Single)
    module C′ = Cov.Window b v small using (module Single)
  module At (h s : ℕ) {X Y : Pointed₀} (source : S.Tower (4 + h) X) (target : T.Tower (4 + h) Y)
    (u : X →∙ Y) (m : P.Map (4 + h) source target u) where
    private
      module F = C.Single (source .fst) using (module F; complete)
      module M = C.Single (source .snd .fst) using (module F; complete)
      module E = C.Single (source .snd .snd .fst) using (module F; complete)
      module F′ = C′.Single (target .fst) using (module F; complete)
      module M′ = C′.Single (target .snd .fst) using (module F; complete)
      module E′ = C′.Single (target .snd .snd .fst) using (module F; complete)
      module A = W.Row (source .fst) using (module In; ample)
      module B = W.Row (source .snd .fst) using (module In; ample)
      module Z = W.Row (source .snd .snd .fst) using (module In; ample)
      module A′ = V.Row (target .fst) using (module In; ample)
      module B′ = V.Row (target .snd .fst) using (module In; ample)
      module Z′ = V.Row (target .snd .snd .fst) using (module In; ample)
      m₁ = m .snd .snd
      m₂ = m₁ .snd .snd
      module Maps = Triple.At F.F.obs M.F.obs E.F.obs F′.F.obs M′.F.obs E′.F.obs
        u (m .fst) (m₁ .fst) (m₂ .fst) (m .snd .fst) (m₁ .snd .fst) (m₂ .snd .fst) using (map)
    map = Maps.map
    module From (w₀ : A.In.Values s) (w₁ : B.In.Values (suc s)) (w₂ : Z.In.Values (2 + s))
      (c₀ : A′.In.Values s) (c₁ : B′.In.Values (suc s)) (c₂ : Z′.In.Values (2 + s))
      (i : W.Pair.From.Law (2 + h) source s w₀ w₁)
      (o : W.Pair.From.Law (suc h) (source .snd) (suc s) w₁ w₂)
      (i′ : V.Pair.From.Law (2 + h) target s c₀ c₁)
      (o′ : V.Pair.From.Law (suc h) (target .snd) (suc s) c₁ c₂) where
      private
        module Left = Reader.Window.Triple.From b w room range h source s w₀ w₁ w₂ i o using (module In)
        module Right = Reader.Window.Triple.From b v small range h target s c₀ c₁ c₂ i′ o′ using (module In)
        cut₁ = R.Row.Change.restrict (source .snd .fst) (suc s) w₁
        pull₁ = P.Row.From.values (source .snd) (target .snd) (m .fst) m₁ (suc s) c₁
        module C₀ = R.Pair.Restrict (2 + h) source s w₀ w₁ i using (square)
        module C₁ = R.Pair.Restrict (suc h) (source .snd) (suc s) w₁ w₂ o using (square)
        module P₀ = P.Pair (2 + h) source target u m s c₀ c₁ using (chain)
        module P₁ = P.Pair (suc h) (source .snd) (target .snd) (m .fst) m₁ (suc s) c₁ c₂ using (chain)
      module With (prior : R.Row.In.Values (source .snd .fst) s)
        (next : R.Row.In.Values (source .snd .snd .fst) (suc s)) where
        private module Track = D.Triple.At (suc h) source s cut₁ pull₁ prior next using (Identity)
        module Grade (t : ℕ) (ok : t ≤ v) where
          private
            n = h + b + t
            bigger = ≤-trans ok fits
            module N = Compare.At.From F.F.obs M.F.obs E.F.obs F′.F.obs M′.F.obs E′.F.obs
              u (m .fst) (m₁ .fst) (m₂ .fst) (m .snd .fst) (m₁ .snd .fst) (m₂ .snd .fst)
              range s (h + b) v w fits A.ample B.ample Z.ample A′.ample B′.ample Z′.ample t ok
              (F.complete (2 + n) t bigger refl) (M.complete (suc n) t bigger refl) (E.complete n t bigger refl)
              (F′.complete (2 + n) t ok refl) (M′.complete (suc n) t ok refl) (E′.complete n t ok refl)
              w₀ w₁ w₂ c₀ c₁ c₂ using (module Under)
            module U = N.Under (C₀.square t ok) (C₁.square t ok) (i t bigger) (o t bigger)
              (P₀.chain i′ t ok) (P₁.chain o′ t ok) (i′ t ok) (o′ t ok) prior next using (natural)
          abstract
            natural : Track.Identity → Left.In.read t bigger ≡ compGroupHom (H.Induced.onHomologyHom (map n)) (Right.In.read t ok)
            natural track = Left.In.read-computes t bigger ∙ U.natural (track t ok)
              ∙ cong (compGroupHom (H.Induced.onHomologyHom (map n))) (sym (Right.In.read-computes t ok))
