{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteWeightedCupPowerEntries where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as Fin
import Cubical.Data.Vec.Base as Vec
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomEquiv; 0ₕ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteWeightedCupPowers as Powers
import HopfInvariantOne.Geometry.FiniteExternalCupTensor as Tensor

import HopfInvariantOne.Geometry.FiniteWeightedCupPowerAxis as Axis
import HopfInvariantOne.Algebra.FiniteWeightRowRead as Read

module At (Y M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (rep : (m : M) → Y → EM ℤ/2 (weight m)) where
  module P = Powers.At Y M finite weight rep using (module C; module R; module P; module From; G; V)
  module From (D : ℕ) (b : P.C.Basis D) where
    module W = P.From D b using (module Step; chart)
    module Step (s t : ℕ) (le : t ≤ D) = Axis.At.From.Step Y M finite weight rep D b s t le using (join; hit; miss)
    private
      element : ℕ → ℕ → Type₀
      element s t = P.G s t .fst
      coordinate : (s t : ℕ) → t ≤ D → element s t → P.R.Row s t → ℤ/2 .fst
      coordinate s t le = W.chart s t le .fst .fst
      one : element 0 0
      one = ST.∣ (λ _ → fone) ∣₂
      starts : (le : 0 ≤ D) (u : P.R.Row 0 0) → coordinate 0 0 le one u ≡ fone
      starts le u = refl
    module Ind = Read.At.From M finite weight D element coordinate one starts Step.join Step.hit Step.miss using (class; selected; missing)
    open Ind public
