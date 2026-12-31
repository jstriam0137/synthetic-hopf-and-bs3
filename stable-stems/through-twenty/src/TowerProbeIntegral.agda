{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeIntegral where

-- On Σ⁴³(CP∞ × CP∞) the odd obstruction to an integral lift
-- vanishes for every even monomial before suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TowerProbeBase using (P; a; b)
open import ProjectiveOverlap using (clear)
import SphereReductionDomain
import IntegralReductionFibre

module I = SphereReductionDomain.At 54

abstract
  first : T.∥ Sq⁺∙ 51 1 ∘∙ a ≡ const∙ _ _ ∥₁
  first = clear 43 4 _ (isConnectedEM 52) (hLevelEM ℤ/2 52) _

  fifth : T.∥ Sq⁺∙ 51 5 ∘∙ a ≡ const∙ _ _ ∥₁
  fifth = clear 43 6 _ (isConnectedEM 56) (hLevelEM ℤ/2 56) _

  integral : T.∥ Σ[ r ∈ (P →∙ I.Z) ] I.s ∘∙ r ≡ b ∥₁
  integral = IntegralReductionFibre.At.lift 53
    (clear 43 6 _ (isConnectedKn 55) (Tr.isOfHLevelTrunc _)) b
