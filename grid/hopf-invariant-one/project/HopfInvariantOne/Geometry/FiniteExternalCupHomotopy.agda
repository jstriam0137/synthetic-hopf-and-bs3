{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ; isProp→isSet)
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Cup
import HopfInvariantOne.Geometry.FiniteExternalCupLoopSum as Group
import HopfInvariantOne.Geometry.FiniteLoopProductCoordinates as Coords
import HopfInvariantOne.Geometry.FiniteTruncProduct as Trunc

Πₖ : ℕ → Pointed₀ → Type₀
Πₖ k X = ST.∥ typ (Loops k X) ∥₂
action : (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y) → Πₖ k X → Πₖ k Y
action k f = ST.map (lift-map k f .fst)
module Domain {n : ℕ} (X : F.Fin n → Pointed₀) (k : ℕ) where
  read : Πₖ k (Cup.Product.P X) → (i : F.Fin n) → Πₖ k (X i)
  read a i = action k (Cup.Product.projection X i) a
  private
    through : Πₖ k (Cup.Product.P X) ≃ ((i : F.Fin n) → Πₖ k (X i))
    through = compEquiv (isoToEquiv (ST.setTruncIso (equivToIso (Coords.read X k , Coords.coordinates X k))))
      (isoToEquiv (Trunc.coordinates n (λ i → typ (Loops k (X i)))))
    agrees : (a : Πₖ k (Cup.Product.P X)) → through .fst a ≡ read a
    agrees = ST.elim (λ _ → isProp→isSet (isSetΠ (λ i → ST.squash₂) _ _)) λ _ → refl
  coordinates : Πₖ k (Cup.Product.P X) ≃ ((i : F.Fin n) → Πₖ k (X i))
  coordinates = read , subst isEquiv (funExt agrees) (through .snd)

module GroupSum (k : ℕ) (X : Pointed₀) where
  T = Πₖ (suc k) X
  add : T → T → T
  add = ST.rec2 ST.squash₂ λ a b → ST.∣ Group.multiply k X a b ∣₂
  sum : (n : ℕ) → (F.Fin n → T) → T
  sum zero a = ST.∣ pt (Loops (suc k) X) ∣₂
  sum (suc n) a = add (a F.zero) (sum n (λ j → a (F.suc j)))
  truncates : (n : ℕ) (a : F.Fin n → typ (Loops (suc k) X)) →
    ST.∣ Group.Fold.total k X n a ∣₂ ≡ sum n (λ i → ST.∣ a i ∣₂)
  truncates zero a = refl
  truncates (suc n) a = cong (add ST.∣ a F.zero ∣₂) (truncates n (λ i → a (F.suc i)))

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i PlusBis.+' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) where
  module C = Cup.At Y R d n p q degree basis
  module D (k : ℕ) = Domain C.X k
  module M = Group.Mapping C.X (λ i → isHomogeneousEM (p i)) C.S.W C.Φ C.column C.Comparison.on-axis
  -- The actual map on positive homotopy groups is the finite sum of the
  -- individual cup-column maps evaluated on the actual product projections.
  positive : (k : ℕ) (a : Πₖ (suc k) (Cup.Product.P C.X)) →
    action (suc k) C.Φ a ≡ GroupSum.sum k C.S.W n (λ i → action (suc k) (C.column i) (D.read (suc k) a i))
  positive k = ST.elim (λ _ → ST.isSetPathImplicit) λ h →
    cong ST.∣_∣₂ (M.applied k h) ∙ GroupSum.truncates k C.S.W n _
