{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyEtaNotDouble where

-- The second square on the looped cone detects the obstruction
-- for the Whitehead square followed by the suspended Hopf map.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import TripleLoopSquare as L
import TripleLoopDetection
import EtaCompositeObstruction

w = L.Comparison.A.W.w 18
module G = EtaCompositeObstruction.At 13
module B = G.For w
open B public using (g; U)
open B.Given (T.map (L.At.detect 18 36 2 (19 , refl))
  (TripleLoopDetection.At.detects 15 refl)) public using () renaming (blocked to obstruction)
