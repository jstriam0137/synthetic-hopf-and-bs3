{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DoubleWordRange where

-- Double suspension tests for a variable stem. The graph of
-- evaluation requires one column for each word degree in range.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import LoopDetection using (Killed)
open import MultipleLift using (Divides)
import WordTransfer
import WordTest

module At (g r m : ℕ) where
  private module F = WordTransfer.On g using (module S; module W)
  module S = F.S
  module W = F.W
  module V = S.At m r
  Test : Type₁
  Test = (A : AbGroup ℓ-zero) → Killed m (AbGroup→Group A) →
    W.At.R.H.C.All A (9 + r)
  abstract
    transfer : Test → Divides m V.E
    transfer t = V.transfer λ A h → isEquiv→isEmbedding
      (WordTest.On.restriction S.X W.c A (5 + r)
        (W.At.R.H.promote A (9 + r) (t A h)))
