{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockTensorFunctional where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; _and_; and-comm)
open import Cubical.Data.Unit using (Unit)
import Cubical.Data.FinData as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom; GroupEquiv→GroupHom; compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (H⁰[Unit,G]≅G)
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Geometry.ProjectiveBlockProducts as Blocks
import HopfInvariantOne.Geometry.TaggedExternalRead as R
open import HopfInvariantOne.Geometry.ProjectivePairingDefinition using (pair)
open import HopfInvariantOne.Geometry.ProjectivePairingProductLaw using (law)
open import HopfInvariantOne.Geometry.ProjectivePowerCoordinates using (Product)

unit-read : R.Read Unit
unit-read zero = GroupEquiv→GroupHom (compGroupEquiv H⁰[Unit,G]≅G Bits.binary)
unit-read (suc d) = trivGroupHom

module At (r : ℕ) where
  Y = Product r
  B = Blocks.Blocks Y
  module P = Blocks.At Y using (external)
  tensor : (b : ℕ) → (F.Fin b → R.Read Y) → R.Read (B b)
  tensor zero slot = unit-read
  tensor (suc b) slot = pair r (B b) (tensor b (λ i → slot (F.suc i))) (slot F.zero)
  evaluates : (b : ℕ) (slot : F.Fin b → R.Read Y) (v : F.Fin b → R.Class Y) →
    R.read (B b) (tensor b slot) (P.external b v) ≡ Blocks.allFinite b (λ i → R.read Y (slot i) (v i))
  evaluates zero slot v = refl
  evaluates (suc b) slot v = law r (B b) (tensor b (λ i → slot (F.suc i))) (slot F.zero) (P.external b (λ i → v (F.suc i))) (v F.zero)
    ∙ and-comm _ _ ∙ cong (R.read Y (slot F.zero) (v F.zero) and_) (evaluates b (λ i → slot (F.suc i)) (λ i → v (F.suc i)))
