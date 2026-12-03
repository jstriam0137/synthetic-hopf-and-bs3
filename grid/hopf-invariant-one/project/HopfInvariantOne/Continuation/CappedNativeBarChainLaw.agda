{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeBarChainLaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Algebra.MilnorBigraded as N
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.CappedNativeBarRow as Cap
import HopfInvariantOne.Continuation.CappedNativeBarSquare as Square
import HopfInvariantOne.Continuation.CappedNativeBarExtension as Ext

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst)
  (closed : N.d j 1 .fst β ≡ AbGroupStr.0g (N.N j 2 .snd)) (p k K w : ℕ)
  (split : k + j ≡ K) (small : w ≤ k) (large : w ≤ K)
  (small′ : w ≤ suc k) (large′ : w ≤ suc K)
  {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) where
  private
    U = PointedArrow.Cofiber f
    L = PointedArrow.Cofiber g
    ar = p + 1
    module B = Bar.In range using (free-leading; differential)
    module V = Word.At range (suc p) K w large U
    module T = Word.At range p (suc K) w large′ L
    module H = Word.At range (suc ar) k w small U
    module R = Word.At range ar (suc k) w small′ L
    module C = Cap.At range j β (suc p) k K w split small large U
    module D = Cap.At range j β p (suc k) (suc K) w (cong suc split) small′ large′ L
    module E = Ext.At range j β (suc p) k K w split small large U
    module F = Ext.At range j β p (suc k) (suc K) w (cong suc split) small′ large′ L
    module S = Square.At range j β closed p k K w split small large small′ large′ f g
    module Diff (d : ℕ) = Geo.Differential f g ℤ/2 (suc (k + d)) using (differential)
  module From (u : V.Values) (v : T.Values) where
    private
      module Q = S.From u v
      high = H.In.extension (C.From.values u)
      low = R.In.extension (D.From.values v)
    abstract
      mapped : Q.Law → (d : ℕ) (b : d ≤ w) (z : B.free-leading d (suc ar) .fst) →
        Diff.differential d .fst (high d b .fst z) ≡ low d b .fst (B.differential d ar .fst z)
      mapped law d b z = cong (Diff.differential d .fst) (E.From.agrees u d b z)
        ∙ Q.commutes law d b z ∙ sym (F.From.agrees v d b (B.differential d ar .fst z))
