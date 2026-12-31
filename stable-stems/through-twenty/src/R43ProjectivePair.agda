{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43ProjectivePair where

-- If both degree-59 inputs lift integrally, the second comparison
-- is a first square. The path between the inputs need not be fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)
open import PointwiseAdem using (E; add)
import EMTrackClass
module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
open import R43IntegralTriangles using (module D59; module D60; Q)
import R43ThirdIntegral as Third

import R43SecondarySquare as S
import R43JoinedArms as J₁
open J₁ using (F; V; w; t; common; at-left; at-right; at-zero; at-bottom)

import R43JoinedSquare as JS
import EMTrackComparison
import SecondaryReduction as Sec
open J₁ using (T; left; convert; to-P; other; bridge; seven)

module D = EMTrackComparison.Over.Along ℤ/2 59 D60.first
module M = EMTrackComparison.Over.Along ℤ/2 59 Q
Form : E 60 → Type
Form z = Σ[ a ∈ E 59 ] z ≡ Sq⁺ 59 1 a

abstract
    both : {x y : E 59} {u : E 60} (p : u ≡ D59.first x) (q : u ≡ D59.first y)
      (a b : typ D59.Z) (m : x ≡ D59.red a) (n : y ≡ D59.red b) →
      Form (Δ.δ 59 (Sec.long {x = x} p) (Sec.long {x = y} q))
    both {x} {y} {u} p q a b m n = add 59 s t₀ ,
      Δ.combine 59 (Sec.long {x = x} p) (Sec.apply r) (Sec.long {x = y} q)
      ∙ cong₂ (add 60) (A.integral a m)
        (JS.Split.reverse (Sec.apply r) (Sec.long {x = y} q) ∙ B.integral b n)
      ∙ sym (Sq⁺-additive 59 1 s t₀)
      where
      r : u ≡ 0ₖ 60
      r = p ∙ cong D59.first m ∙ D59.integral a
      module A = Sec.Compare {x = x} p r
      module B = Sec.Compare {x = y} q r
      s t₀ : E 59
      s = A.short m (D59.integral a)
      t₀ = B.short n (D59.integral b)
