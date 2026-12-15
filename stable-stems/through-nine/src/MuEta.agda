{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuEta where

-- Since η₃ is E(Hopf), the composite η₃ ∘ Eu is E(Hopf ∘ u).
-- The existing fourth-stem calculation kills E on all of π₆(S²).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.FourthStem using (suspension-zero)
open import SuspendedEtaChain using (η₃)
import StemSeven.EtaPre as Pre

abstract
  null : (u : S₊∙ 6 →∙ S₊∙ 3) → ∣ η₃ ∘∙ suspFun∙ (fst u) ∣₂ ≡ 1π' 7
  null u = cong ∣_∣₂ (cong (η₃ ∘∙_) (Pre.With.to-normal u)
    ∙ sym (suspend-composite-at 2 5 HopfMap u)) ∙ suspension-zero (HopfMap ∘∙ u)
