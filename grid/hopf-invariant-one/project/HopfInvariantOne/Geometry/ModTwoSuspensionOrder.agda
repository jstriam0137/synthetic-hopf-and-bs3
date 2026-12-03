{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ModTwoSuspensionOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ConnectingSuspensionOrder as O
import HopfInvariantOne.Geometry.DoubleSuspensionOrderAdjunction as Adj
import HopfInvariantOne.Geometry.ModTwoLoopCoordinateTransposition as T

module At (X : Pointed₀) (d : ℕ) where
  private
    K = EM∙ ℤ/2 (2 + d)
    SX = Susp∙ (typ X)
    SSX = Susp∙ (typ SX)
    change = O.Order.change X
    i : Iso (X →∙ Ω (Ω K)) (SX →∙ Ω K)
    i = ΩSuspAdjointIso
    j : Iso (SX →∙ Ω K) (SSX →∙ K)
    j = ΩSuspAdjointIso
  abstract
    on-map : (v : SSX →∙ K) → v ∘∙ change ≡ v
    on-map v = cong (_∘∙ change) (sym cancel) ∙ Adj.At.computes f
      ∙ cong (λ h → Iso.fun j (Iso.fun i h))
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → T.At.on-square d (f .fst x)))
      ∙ cancel
      where
      f : X →∙ Ω (Ω K)
      f = Iso.inv i (Iso.inv j v)
      cancel : Iso.fun j (Iso.fun i f) ≡ v
      cancel = cong (Iso.fun j) (Iso.sec i (Iso.inv j v)) ∙ Iso.sec j v
    on-class : (u : coHomRed (2 + d) ℤ/2 SSX) → coHomFun∙ (2 + d) change u ≡ u
    on-class = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ST.∣_∣₂ (on-map v)
