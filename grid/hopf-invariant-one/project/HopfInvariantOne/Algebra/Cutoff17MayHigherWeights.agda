{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17MayHigherWeights where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.Cutoff17MayKernels as Kernel
import HopfInvariantOne.Algebra.Cutoff17MayImage as Image
import HopfInvariantOne.Algebra.MayBigradedSecondPage as Page

module At (d : ℕ) (degree : d ≡ Family.At.d 0) where
  private
    module Q (p : ℕ) = Page.InDegree.Page d (suc p) 1
    Vanish : ℕ → Type₀
    Vanish p = (z : Q.Homology p .fst) → z ≡ Q.Hg.0g p
    later : (q : ℕ) → 4 + q ≡ 3 → ⊥
    later q e = N.snotz (N.injSuc (N.injSuc (N.injSuc e)))
    module K = Kernel.At d 5 degree
    module I = Image.At.Detected d degree K.coordinates (K.Nonminimal.injective (later 3))
    middle : Vanish 5
    middle = I.vanish
  module Above (q : ℕ) where
    private
      p = 2 + q
      module Kq = Kernel.At.Nonminimal d p degree (later q)
      choose : Dec (4 + q ≡ 7) → Vanish p
      choose (yes e) = subst Vanish (sym (N.injSuc (N.injSuc e))) middle
      choose (no other) = Kq.vanish other
    vanish : Vanish p
    vanish = choose (N.discreteℕ (4 + q) 7)
