{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarWordExtensionRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BarExtensionTaggedCoefficient as Tagged
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Params
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tag
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar

-- Only the bar generator range is restricted.  X may be a cofiber of
-- a layer whose presentation includes EM coordinates above v.
module At (range : G.Cutoffs) (s k v w : ℕ) (fits : v ≤ w)
  (small : v ≤ k) (large : w ≤ k) (X : Pointed₀) where
  private
    module L = Ext.At range s k v small X using (H; Values; module In)
    module R = Ext.At range s k w large X using (Values; module In)
    up : {r : ℕ} → r ≤ v → r ≤ w
    up e = ≤-trans e fits
  restrict : R.Values → L.Values
  restrict f r i = f r (up i)
  module From (f : R.Values) (r : ℕ) (i : r ≤ v) where
    private
      module N = L.In (restrict f) r i using (extension; on-unit)
      module W = R.In f r (up i) using (extension; on-unit)
      module B = G.In.At range (suc s) r using (module P)
      module T = Test.At.Into range s r (L.H r) N.extension W.extension using (OnPositive; complete)
      module A = Tagged.At.In range s k v small X (restrict f) r i using (module Cell)
      module D = Tagged.At.In range s k w large X f r (up i) using (module Cell)
      module P (q : B.P.Profile) = Params.Cell s k v small r i q using (fits; stable)
      axes : T.OnPositive
      axes q (β , z) = Tag.On.extract X (A.Cell.on-word q β z (P.fits q) (P.stable q)
        ∙ sym (D.Cell.on-word q β z (up (P.fits q)) (P.stable q)))
    abstract
      agrees : (x : Bar.In.free-leading range r s .fst) → N.extension .fst x ≡ W.extension .fst x
      agrees = T.complete (λ z → N.on-unit z ∙ sym (W.on-unit z)) axes
