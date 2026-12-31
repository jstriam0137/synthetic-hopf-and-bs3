{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeOperation where

-- The corrected fifth observation exists over every realization.
-- Two such observations differ by a fourth-stage class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H)
open import StableProfiles using (P2; P3; R3)
open import TwentyRelativeDomain
import AdamsContraction as Chain

import StableFiberCohomology as ExactFiber
import TwentyRelativeStage as Stage
open Stage using (module M)

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : Stage.At.Realization l X o ready presented) where
  module A = Stage.At.Given l X o ready presented v using (relation)
  module S = Stage.At.Given.O.S l X o ready presented v using (q; projection; next)
  module E = ExactFiber.At 40 S.q (isConnectedSubtr 42 1 (Stage.At.W.E.connected l X o ready presented)) M.connected
    using (module Range)
  module U = E.Range ℤ/2 63 (18 , refl) using (δ; realize)

  Boundary = M.expression 22 test
  Observation = Σ[ a ∈ fst (H S.next 63) ] fst U.δ a ≡ Boundary

  abstract
    exists : T.∥ Observation ∥₁
    exists = U.realize Boundary A.relation
