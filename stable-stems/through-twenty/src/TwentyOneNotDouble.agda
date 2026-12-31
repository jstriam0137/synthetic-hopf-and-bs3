{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyOneNotDouble where

-- The class Sq² on Ω³S²² obstructs a double desuspension of W₂₁.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import TripleLoopSquare as L
import TripleLoopDetection
import SquareObstruction

module J = L.Comparison 19
w = J.A.W.w
module Test = SquareObstruction.At.For 1 15 w
open Test.Given (T.map (L.At.detect 19 38 2 (20 , refl))
  TripleLoopDetection.TwentyOne.detects) public using (blocked; nonzero)
