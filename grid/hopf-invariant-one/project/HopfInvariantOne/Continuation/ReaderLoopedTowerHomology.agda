{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedTowerHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Bar
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Cov
import HopfInvariantOne.Geometry.FiniteBarRowReader as Reader
import HopfInvariantOne.Continuation.ReaderLoopedTower as Pull
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Cut
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Hom
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Geometry.RestrictedHomotopicTripleReaders as Same
import HopfInvariantOne.Continuation.ReaderLoopedPulledHomology as Compare
import HopfInvariantOne.Continuation.ReaderLoopedBarPairing as Pair
import HopfInvariantOne.Comparison.Homology as H

module Window (b r w v : ℕ) (room : w ≤ b) (small : v ≤ b + r) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    module S = Stages.Window b w room using (Tower)
    module T = Stages.Window (b + r) v small using (Tower)
    module W = Bar.Window b w room range using (module Row; module Pair)
    module V = Bar.Window (b + r) v small range using (module Row; module Pair)
    module R = Cut.Window b w v room fits range using (module Row; module Pair)
    module P = Pull.Window b r w v room small fits range using (grade; Map; module Row; module Pair)
    module D = Hom.Window b w v room fits range using (module Triple)
    module C = Cov.Window b w room using (module Single)
    module C′ = Cov.Window (b + r) v small using (module Single)
  module At (h s : ℕ) {X Y : Pointed₀} (source : S.Tower (4 + h) X) (target : T.Tower (4 + h) Y)
    (u : X →∙ (Ω^ r) Y) (m : P.Map (4 + h) source target u) where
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
      k = h + b
      k′ = h + (b + r)
      module L′ (t : ℕ) = H.Construction (Actual.At.source F.F.obs M.F.obs E.F.obs (k + t)) using (Cycles; Homology; class)
      module R′ (t : ℕ) = H.Construction (Actual.At.source F′.F.obs M′.F.obs E′.F.obs (k′ + t)) using (Cycles; Homology; class)
    module From (w₀ : A.In.Values s) (w₁ : B.In.Values (suc s)) (w₂ : Z.In.Values (2 + s))
      (c₀ : A′.In.Values s) (c₁ : B′.In.Values (suc s)) (c₂ : Z′.In.Values (2 + s))
      (i : W.Pair.From.Law (2 + h) source s w₀ w₁)
      (o : W.Pair.From.Law (suc h) (source .snd) (suc s) w₁ w₂)
      (i′ : V.Pair.From.Law (2 + h) target s c₀ c₁)
      (o′ : V.Pair.From.Law (suc h) (target .snd) (suc s) c₁ c₂) where
      private
        module Left = Reader.Window.Triple.From b w room range h source s w₀ w₁ w₂ i o using (module In)
        module Right = Reader.Window.Triple.From (b + r) v small range h target s c₀ c₁ c₂ i′ o′ using (module In)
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
            n′ = k′ + t
            cap₀ = ≤-trans fits A.ample
            cap₁ = ≤-trans fits B.ample
            cap₂ = ≤-trans fits Z.ample
            low₀ = F.complete (2 + n) t bigger refl
            low₁ = M.complete (suc n) t bigger refl
            low₂ = E.complete n t bigger refl
            high₀ = F′.complete (2 + n′) t ok refl
            high₁ = M′.complete (suc n′) t ok refl
            high₂ = E′.complete n′ t ok refl
            pull₀ = P.Row.From.values source target u m s c₀
            pull₂ = P.Row.From.values (source .snd .snd) (target .snd .snd) (m₁ .fst) m₂ (2 + s) c₂
            module HT = Same.At.From.Under.Maps.With F.F.obs M.F.obs E.F.obs range s k v w fits A.ample B.ample Z.ample
              t ok low₀ low₁ low₂ w₀ w₁ w₂ pull₀ pull₁ pull₂ (C₀.square t ok) (C₁.square t ok)
              (i t bigger) (o t bigger) (P₀.chain i′ t ok) (P₁.chain o′ t ok) prior next using (agrees)
            module N = Compare.At.From.With F.F.obs M.F.obs E.F.obs F′.F.obs M′.F.obs E′.F.obs r
              (m₁ .fst) (m .fst) (m₁ .snd .fst) range s k k′ v (P.grade h) (P.grade (2 + h))
              cap₀ cap₁ cap₂ A′.ample B′.ample Z′.ample t ok low₀ low₁ low₂ high₀ high₁ high₂
              pull₀ pull₂ c₀ c₁ c₂ (P₀.chain i′ t ok) (P₁.chain o′ t ok) (i′ t ok) (o′ t ok) using (natural)
            module Mid = Pair.Regraded.From M.F.obs M′.F.obs r (m₁ .fst) (m .fst) (m₁ .snd .fst)
              range (suc s) (suc k) (suc k′) v (P.grade h) (P.grade (2 + h)) cap₁ B′.ample c₁ t ok using (relative)
          abstract
            natural : (map : AbGroupHom (L′.Homology t) (R′.Homology t)) (cycles : L′.Cycles t .fst → R′.Cycles t .fst)
              (classes : ∀ z → map .fst (L′.class t z) ≡ R′.class t (cycles z))
              (middle : ∀ z → Mid.relative (z .fst) ≡ cycles z .fst) → Track.Identity →
              Left.In.read t bigger ≡ compGroupHom map (Right.In.read t ok)
            natural map cycles classes middle track = Left.In.read-computes t bigger
              ∙ HT.agrees (track t ok) ∙ N.natural map cycles classes middle
              ∙ cong (compGroupHom map) (sym (Right.In.read-computes t ok))
