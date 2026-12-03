{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashIntersectionNullity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous→∙)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.LoopMappingTranspose using (one-equivalence)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-loop-equivalence)
open import HopfInvariantOne.Geometry.CoefficientTrivialization using (module MapsToTruncated)

-- A one-degree gap gives uniqueness of pointed nullhomotopies on the
-- intersection of the two first product arms.
mapping-set : (d : ℕ) (A : Pointed₀) → isConnected (2 + d) (typ A)
  → isSet (A →∙ EM∙ ℤ/2 (suc d))
mapping-set d A conn f g p = J (λ g p → (q : f ≡ g) → p ≡ q)
  (λ q → isContr→isProp (at f) refl q) p
  where
  K = EM∙ ℤ/2
  E = K (suc d)
  M = (A →∙ E ∙)
  maps = MapsToTruncated.pointed-maps-contractible (suc d) A conn (K d) (hLevelEM ℤ/2 d)
  base : isContr (typ (Ω M))
  base = isOfHLevelRetractFromIso 0 (equivToIso (one-equivalence A E .fst))
    (isOfHLevelRetractFromIso 0 (invIso (pre∘∙equiv {A = A} (standard-loop-equivalence d))) maps)
  at : (z : typ M) → isContr (z ≡ z)
  at z = subst (λ P → isContr (typ (Ω P))) (isHomogeneous→∙ {A∙ = A} (isHomogeneousEM (suc d)) z) base
