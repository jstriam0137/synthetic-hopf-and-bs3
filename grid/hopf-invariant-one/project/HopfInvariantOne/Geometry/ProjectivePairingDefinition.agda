{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectivePairingDefinition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom)
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.ProjectiveLastFactorExtension as L
open import HopfInvariantOne.Geometry.ProjectivePowerCoordinates using (Product)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP

base-rows : (A : Type₀) → R.Read A → R.Read RP.X → ℕ → R.Read A
base-rows A α β q p = compGroupHom (α p) (R.left-gate (β q .fst (RP.gen q)))

pair : (r : ℕ) (A : Type₀) → R.Read A → R.Read (Product r) → R.Read (A × Product r)
pair zero A α β = L.At.extend A (base-rows A α β)
pair (suc r) A α β d = compGroupHom (coHomHom d (R.Associate.rebracket A (Product r) RP.X))
  (L.At.extend (A × Product r) (λ q → pair r A α (R.At.post (Product r) RP.X β (L.At.generator (Product r) q))) d)
