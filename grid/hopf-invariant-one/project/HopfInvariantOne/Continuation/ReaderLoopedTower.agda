{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-comm)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Full
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Restricted
import HopfInvariantOne.Continuation.ReaderLoopedBarWord as Pull
import HopfInvariantOne.Geometry.CanonicalLoopedCutoffTower as Loop
import HopfInvariantOne.Continuation.ReaderLoopedBarChain as Square

module Window (b l w v : ℕ) (room : w ≤ b) (room' : v ≤ b + l) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    module S = Stages.Window b w room using (Tower; Layer)
    module T = Stages.Window (b + l) v room' using (Tower; Layer)
    module R = Restricted.Window b w v room fits range using (module Row; module Pair; Tail)
    module C = Full.Window (b + l) v room' range using (module Row; module Pair; Tail)
  grade : (h : ℕ) → l + (suc h + b) ≡ suc h + (b + l)
  grade zero = +-suc l b ∙ cong suc (+-comm l b)
  grade (suc h) = +-suc l (suc h + b) ∙ cong suc (grade h)
  open Loop.Window b l w v room room' fits public using (Map)
  module Row {h : ℕ} {X Y : Pointed₀} (src : S.Tower (suc h) X) (tgt : T.Tower (suc h) Y)
    (f : X →∙ (Ω^ l) Y) (m : Map (suc h) src tgt f) (s : ℕ) where
    private
      module A = S.Layer (src .fst) using (module S)
      module B = T.Layer (tgt .fst) using (module S)
      module U = R.Row (src .fst) using (k; ample)
      module V = C.Row (tgt .fst) using (k; ample)
      module P = Pull.At A.S.projection B.S.projection l (m .fst) f (m .snd .fst)
        range s U.k V.k v (grade h) U.ample V.ample using (degree; module From)
    open P public using (degree)
    module From (x : C.Row.In.Values (tgt .fst) s) = P.From x using (values; module In)
  module Pair (h : ℕ) {X Y : Pointed₀} (src : S.Tower (2 + h) X) (tgt : T.Tower (2 + h) Y)
    (f : X →∙ (Ω^ l) Y) (m : Map (2 + h) src tgt f) (s : ℕ)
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
      module P = Square.At.From S₁.S.projection S₀.S.projection T₁.S.projection T₀.S.projection l (m .snd .snd .fst) (m .fst) f
        (m .snd .snd .snd .fst) (m .snd .fst) range s B.k (suc h + (b + l)) v (grade h) B.ample V.ample A.ample U.ample z u using (square)
    abstract
      chain : C.Pair.From.Law h tgt s u z → R.Pair.From.Law h src s
        (Row.From.values src tgt f m s u) (Row.From.values (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z)
      chain = P.square
  pull-tail : (h : ℕ) {X Y : Pointed₀} (src : S.Tower (2 + h) X) (tgt : T.Tower (2 + h) Y)
    (f : X →∙ (Ω^ l) Y) (m : Map (2 + h) src tgt f) (s : ℕ)
    (u : C.Row.In.Values (tgt .fst) s) (z : C.Row.In.Values (tgt .snd .fst) (suc s)) →
    C.Tail h tgt s u z → R.Tail h src s (Row.From.values src tgt f m s u)
      (Row.From.values (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z)
  pull-tail zero src tgt f m s u z rest = tt
  pull-tail (suc h) src tgt f m s u z (next , law , rest) =
    Row.From.values (src .snd .snd) (tgt .snd .snd) (m .snd .snd .fst) (m .snd .snd .snd .snd) (2 + s) next ,
    Pair.chain h (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z next law ,
    pull-tail h (src .snd) (tgt .snd) (m .fst) (m .snd .snd) (suc s) z next rest
