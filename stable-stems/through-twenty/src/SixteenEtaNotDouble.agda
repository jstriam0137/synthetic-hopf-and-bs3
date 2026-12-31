{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenEtaNotDouble where

-- The second square on the looped cone detects the obstruction
-- for the Whitehead square followed by the suspended Hopf map.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import TripleLoopSquare as L
import TripleLoopDetection
import EtaCompositeObstruction

w = L.Comparison.A.W.w 14
module G = EtaCompositeObstruction.At 9
module B = G.For w
open B public using (g; U)
open B.Given (T.map (L.At.detect 14 28 2 (15 , refl))
  (TripleLoopDetection.At.detects 11 refl)) public using () renaming (blocked to obstruction)
