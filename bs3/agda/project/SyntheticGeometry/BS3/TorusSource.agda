{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.TorusSource where

-- The standard integer Eilenberg--Mac Lane source is identified with
-- the actual two-truncation of the sphere, including its chosen point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.HITs.S1
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.EMRecognition as Recognition

circle-connected : isConnected 2 S¹
circle-connected .fst = Tr.∣ base ∣
circle-connected .snd = Tr.elim (λ _ → isOfHLevelPath 2 (Tr.isOfHLevelTrunc 2) _ _)
  (λ x → PT.rec (Tr.isOfHLevelTrunc 2 _ _) (cong Tr.∣_∣) (isConnectedS¹ x))

module Circle = Recognition.GroupoidModel ℤGroup (S¹ , base)
  circle-connected isGroupoidS¹ (isoToEquiv (invIso ΩS¹Isoℤ))
  (λ a b → sym (intLoop-hom a b)) using (equivalence)

SphereSource : Pointed₀
SphereSource = Tr.∥ S₊ 2 ∥ 4 , Tr.∣ S.north ∣

torus-source : EM∙ ℤAbGroup 2 ≃∙ SphereSource
torus-source = isoToEquiv
  (Tr.mapCompIso (S.congSuspIso (equivToIso (fst Circle.equivalence)))) , refl
