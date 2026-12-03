{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarExtensionAfterDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as A
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as E
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as O
import HopfInvariantOne.Geometry.FreeBarWordExtensionLinearity as L
import HopfInvariantOne.Geometry.NativeBarActionDifferential as N

private
  paste : {U V : Type₀} (f : U → V) (x y : U) (z : V) → x ≡ y → f y ≡ z → f x ≡ z
  paste f x y z p q = cong f p ∙ q

-- Lower composite in the forward chain square. X stays arbitrary.
module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (X : Pointed₀)
  (values : E.At.Values range s k w ample X)
  (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) where
  private
    r = suc a + t
    module Q = O.At.In.InDegree range s k w ample X values a θ t ok using (operate; tail-fits)
    src = Bar.In.free-leading range t (suc s)
    dst = E.At.H range s k w ample X r
    df = Bar.In.differential range t s
    dg = Bar.In.differential range r s
    hi = A.At.action range a θ t (suc s)
    lo = A.At.action range a θ t s
    vt = E.At.In.extension range s k w ample X values t Q.tail-fits
    vr = E.At.In.extension range s k w ample X values r ok
    Gt = Bar.In.free-leading range t s
    Gr = Bar.In.free-leading range r s
    before after : src .fst → Gr .fst
    before x = dg .fst (hi .fst x)
    after x = lo .fst (df .fst x)
    observed : Gt .fst → dst .fst
    observed y = Q.operate .fst (vt .fst y)
    abstract
      linear : (y : Gt .fst) → vr .fst (lo .fst y) ≡ observed y
      linear y = L.At.By.linear range s k w ample X values a θ t ok y
  abstract
    equivariant : (x : src .fst) → vr .fst (before x) ≡ observed (df .fst x)
    equivariant x = paste (vr .fst) (before x) (after x) (observed (df .fst x))
      (N.At.commutes range s a θ t x) (linear (df .fst x))
