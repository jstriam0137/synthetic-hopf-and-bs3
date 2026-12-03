{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedBarTowerPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Full
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Restricted
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Pull
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof
import HopfInvariantOne.Geometry.BarSquarePullback as Square

module Window (b w v : ℕ) (room : w ≤ b) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    small = ≤-trans fits room
    module S = Stages.Window b w room using (Tower; Layer)
    module T = Stages.Window b v small using (Tower; Layer)
    module R = Restricted.Window b w v room fits range using (module Row; module Pair; Tail)
    module C = Full.Window b v small range using (module Row; module Pair; Tail)
  Map : (h : ℕ) {X Y : Pointed₀} → S.Tower h X → T.Tower h Y → X →∙ Y → Type₀
  Map zero src tgt f = Unit
  Map (suc h) src tgt f = Σ[ z ∈ (S.Layer.S.next (src .fst) →∙ T.Layer.S.next (tgt .fst)) ]
    ((f ∘∙ S.Layer.S.projection (src .fst) ≡ T.Layer.S.projection (tgt .fst) ∘∙ z) × Map h (src .snd) (tgt .snd) z)
  module Row {h : ℕ} {X Y : Pointed₀} (src : S.Tower (suc h) X) (tgt : T.Tower (suc h) Y)
    (f : X →∙ Y) (m : Map (suc h) src tgt f) (s : ℕ) where
    private
      module A = S.Layer (src .fst) using (module S)
      module B = T.Layer (tgt .fst) using (module S)
      module U = R.Row (src .fst) using (k; ample)
      induced = Cof.Construction.map A.S.projection B.S.projection (m .fst) f (m .snd .fst)
    module From (x : C.Row.In.Values (tgt .fst) s) = Pull.At.From range s U.k v U.ample induced x using (values; module In)
  module Pair (h : ℕ) {X Y : Pointed₀} (src : S.Tower (2 + h) X) (tgt : T.Tower (2 + h) Y)
    (f : X →∙ Y) (m : Map (2 + h) src tgt f) (s : ℕ)
    (u : C.Row.In.Values (tgt .fst) s) (z : C.Row.In.Values (tgt .snd .fst) (suc s)) where
    private
      module S₀ = S.Layer (src .fst) using (module S)
      module S₁ = S.Layer (src .snd .fst) using (module S)
      module T₀ = T.Layer (tgt .fst) using (module S)
      module T₁ = T.Layer (tgt .snd .fst) using (module S)
      module A = R.Row (src .fst) using (ample)
      module B = R.Row (src .snd .fst) using (ample; k)
      module U = C.Row (tgt .fst) using (ample)
      module V = C.Row (tgt .snd .fst) using (ample)
      module P = Square.Pair.From range s B.k v B.ample V.ample A.ample U.ample S₁.S.projection S₀.S.projection
        T₁.S.projection T₀.S.projection (m .snd .snd .fst) (m .fst) f (m .snd .snd .snd .fst) (m .snd .fst) z u using (square)
    abstract
      chain : C.Pair.From.Law h tgt s u z → R.Pair.From.Law h src s
        (Row.From.values src tgt f m s u) (Row.From.values (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z)
      chain = P.square
  pull-tail : (h : ℕ) {X Y : Pointed₀} (src : S.Tower (2 + h) X) (tgt : T.Tower (2 + h) Y)
    (f : X →∙ Y) (m : Map (2 + h) src tgt f) (s : ℕ)
    (u : C.Row.In.Values (tgt .fst) s) (z : C.Row.In.Values (tgt .snd .fst) (suc s)) →
    C.Tail h tgt s u z → R.Tail h src s (Row.From.values src tgt f m s u)
      (Row.From.values (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z)
  pull-tail zero src tgt f m s u z rest = tt
  pull-tail (suc h) src tgt f m s u z (next , law , rest) =
    Row.From.values (src .snd .snd) (tgt .snd .snd) (m .snd .snd .fst) (m .snd .snd .snd .snd) (2 + s) next ,
    Pair.chain h (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z next law ,
    pull-tail h (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z next rest
