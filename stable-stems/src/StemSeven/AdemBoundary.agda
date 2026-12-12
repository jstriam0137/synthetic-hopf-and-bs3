{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.AdemBoundary where

-- Two proofs of the nonzero James boundary. The first uses only
-- nonvanishing of the composite. The second also computes its sign.
open import StemSeven.JamesThirdCell using (Nonzero)
import StemSeven.CartanAdem as A
import StemSeven.BoundaryDetection as B
import StemSeven.CartanLive as C
import StemSeven.SecondPower as S

abstract
  detected : Nonzero
  detected = B.detect C.test

  identity : S.Test
  identity = A.identity B.low

  by-identity : Nonzero
  by-identity = S.nonzero identity
