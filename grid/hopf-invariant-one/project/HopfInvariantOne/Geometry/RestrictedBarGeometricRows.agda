{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedBarGeometricRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BarWordExtensionRestriction as Narrow
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Wide
import HopfInvariantOne.Geometry.GeometricBarChainSquare as Square

module Window (base w cutoff : ℕ) (room : w ≤ base) (fits : cutoff ≤ w) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower; Layer)
    module W = Wide.Window base w room range using (module Row; module Pair; Tail)
    module P (r : ℕ) = Bar.In range r using (free-leading; differential)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    private module L = T.Layer layer using (module S)
    k = suc h + base
    cap : w ≤ k
    cap = ≤-trans room (≤SumRight {n = base} {k = suc h})
    ample : cutoff ≤ k
    ample = ≤-trans fits cap
    Z = PointedArrow.Cofiber L.S.projection
    module In (s : ℕ) = Ext.At range s k cutoff ample Z using (Values; module In)
    module Change (s : ℕ) = Narrow.At range s k cutoff w fits ample cap Z using (restrict; module From)
  module Pair (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ) where
    private
      module U = Row (t .fst) using (module In; ample)
      module V = Row (t .snd .fst) using (module In; k; ample)
      module L = T.Layer (t .fst) using (module S)
      module M = T.Layer (t .snd .fst) using (module S)
    module From (u : U.In.Values s) (v : V.In.Values (suc s)) where
      private
        module D (r : ℕ) = Geo.Differential M.S.projection L.S.projection ℤ/2 (suc (V.k + r)) using (differential)
        module Low (r : ℕ) (b : r ≤ cutoff) = U.In.In s u r b using (extension)
        module High (r : ℕ) (b : r ≤ cutoff) = V.In.In (suc s) v r b using (extension)
      Law = (r : ℕ) (b : r ≤ cutoff) (z : P.free-leading r (suc s) .fst) → D.differential r .fst (High.extension r b .fst z) ≡ Low.extension r b .fst (P.differential r s .fst z)
      module Test = Square.At.From range s V.k cutoff V.ample U.ample M.S.projection L.S.projection v u using (OnGenerators; complete)


    module Restrict (u : W.Row.In.Values (t .fst) s) (z : W.Row.In.Values (t .snd .fst) (suc s))
      (law : W.Pair.From.Law h t s u z) where
      private
        module A = Row.Change (t .fst) s using (restrict; module From)
        module B = Row.Change (t .snd .fst) (suc s) using (restrict; module From)
        module N = From (A.restrict u) (B.restrict z) using (Law)
      abstract
        square : N.Law
        square r i x = cong (Geo.Differential.differential M.S.projection L.S.projection ℤ/2 (suc (V.k + r)) .fst)
          (B.From.agrees z r i x) ∙ law r (≤-trans i fits) x ∙ sym (A.From.agrees u r i (P.differential r s .fst x))
  Tail : (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ)
    (u : Row.In.Values (t .fst) s) (v : Row.In.Values (t .snd .fst) (suc s)) → Type₀
  Tail zero t s u v = Unit
  Tail (suc h) t s u v = Σ[ z ∈ Row.In.Values (t .snd .snd .fst) (suc (suc s)) ]
    (Pair.From.Law h (t .snd) (suc s) v z × Tail h (t .snd) (suc s) v z)


  restrict-tail : (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ)
    (u : W.Row.In.Values (t .fst) s) (v : W.Row.In.Values (t .snd .fst) (suc s)) →
    W.Tail h t s u v → Tail h t s (Row.Change.restrict (t .fst) s u) (Row.Change.restrict (t .snd .fst) (suc s) v)
  restrict-tail zero t s u v rest = tt
  restrict-tail (suc h) t s u v (z , law , rest) = Row.Change.restrict (t .snd .snd .fst) (2 + s) z ,
    Pair.Restrict.square h (t .snd) (suc s) v z law , restrict-tail h (t .snd) (suc s) v z rest
