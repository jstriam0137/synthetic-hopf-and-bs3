{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17TargetUnique where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.Cutoff17ThirdLine as Line
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops
private
  module O = Ops.At 0
  module G = AbGroupStr (O.Target .snd)

nonzero-is-expected : (x : O.Target .fst) → (x ≡ G.0g → ⊥) → x ≡ O.expected
nonzero-is-expected x nz = PT.rec (G.is-set _ _)
  (λ { (inl e) → Empty.rec (nz e) ; (inr e) → e }) (Line.third-line x)
