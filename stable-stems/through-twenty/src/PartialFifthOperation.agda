{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PartialFifthOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import AdamsTerms using (module At)
open IsGroupHom

-- Lift without the fourth nullhomotopy. The extension records
-- the chosen fifth observation, including its values on every
-- map whose fourth nullhomotopy was already supplied.
open import StableProfiles using (P2; P3; R3)
open import AdamsStage using (Spots; module State)
import TwentyRelativeOperation as Full
import TwentyRelativeStage as Stage
import TwentyRelativeDomain
import PartialFifthStage

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (r : Stage.At.Realization l X o ready presented) where
  module C = TwentyRelativeDomain.On l X o
  module A = Full.Over l X o ready presented r using (Observation; module S)
  module P = PartialFifthStage.Along C.next (λ i → fst (r i))
  open P public using (q; next; projection; ι; square; module At-map)
  private
    c = isConnectedSubtr 42 1 (Stage.At.W.E.connected l X o ready presented)
  open P.Given c public using (Observation)

  Agreement : A.Observation → Observation → Type
  Agreement a b = coHomFun∙ 63 ι (fst b) ≡ fst a

  abstract
    extend : (a : A.Observation) → T.∥ Σ[ b ∈ Observation ] Agreement a b ∥₁
    extend = P.Given.extend c
    read : (a : A.Observation) (b : Observation) → Agreement a b →
      {D : Pointed₀} (v : D →∙ A.S.next) →
      coHomFun∙ 63 (ι ∘∙ v) (fst b) ≡ coHomFun∙ 63 v (fst a)
    read a b e v = sym (Functor.compose ℤ/2 63 v ι (fst b)) ∙ cong (coHomFun∙ 63 v) e
