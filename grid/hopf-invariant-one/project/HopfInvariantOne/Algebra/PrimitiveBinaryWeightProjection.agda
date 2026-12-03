{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryWeightProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool)
import Cubical.Data.Vec.Base as Vec
import HopfInvariantOne.Algebra.PrimitiveBinaryWeightCut as Cut
import HopfInvariantOne.Comparison.Homology as HC

module At (n : ℕ) (ks : Vec.Vec ℕ n) (s : ℕ → Bool) (q : ℕ) where
  open Cut.At n ks s public
  r : ℕ
  r = suc q
  chain : HC.ChainMap (C.complex q) (C.complex q)
  chain .HC.ChainMap.onIncoming = cut q
  chain .HC.ChainMap.onMiddle = cut r
  chain .HC.ChainMap.onOutgoing = cut (suc r)
  chain .HC.ChainMap.incoming-square f = G.square q f
  chain .HC.ChainMap.outgoing-square f = G.square r f
