{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ExternalCupMappingChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; zero; module PlusBis)
open import Cubical.Algebra.Ring
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+[_]ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1; EM→ΩEM+1-hom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map; raise)
open import HopfInvariantOne.Geometry.IteratedCoefficientEquivalence using (raise-equiv)
import HopfInvariantOne.Geometry.IteratedCoefficientEquivalence as Eq
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) where
  module E = Eq.At Y R
  module M = E.M
  G = E.G

  up : (q p : ℕ) → M.Mapping (p +' q) →∙ Ω (M.Mapping (suc p +' q))
  up zero zero = M.delooping 0
  up (suc q) zero = M.delooping (suc q)
  up zero (suc p) = M.delooping (suc p)
  up (suc q) (suc p) = M.delooping (suc p +' suc q)

  up-equiv : (q p : ℕ) → isEquiv (up q p .fst)
  up-equiv zero zero = E.pointwise 0
  up-equiv (suc q) zero = E.pointwise (suc q)
  up-equiv zero (suc p) = E.pointwise (suc p)
  up-equiv (suc q) (suc p) = E.pointwise (suc p +' suc q)

  chart : (q p : ℕ) → typ (M.Mapping q) ≃ typ (Loops p (M.Mapping (p +' q)))
  chart q p = raise (λ n → M.Mapping (n +' q)) (up q) p .fst , raise-equiv (λ n → M.Mapping (n +' q)) (up q) (up-equiv q) p

  classes : (q p : ℕ) → coHom q G Y ≃ ST.∥ typ (Loops p (M.Mapping (p +' q))) ∥₂
  classes q p = isoToEquiv (ST.setTruncIso (equivToIso (chart q p)))
