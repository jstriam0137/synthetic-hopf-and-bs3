{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CartesianIncidentReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; suspFun∙; north; south; merid)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Continuation.CartesianLoopIncidence as Loop
import HopfInvariantOne.Continuation.CurriedSphericalLoopCalibration as Coeff

module At (d : ℕ) {X Y S T V : Pointed₀} (e : X ≃∙ S) (e′ : Y ≃∙ T)
  (v : Y →∙ V) (b : X →∙ Susp∙ (typ Y)) (q : X →∙ Susp∙ (typ V))
  (square : q ≡ suspFun∙ (v .fst) ∘∙ b)
  (diff : (T →∙ EM∙ ℤ/2 d) → S →∙ EM∙ ℤ/2 (suc d)) where
  private
    K = EM∙ ℤ/2
    k = ≃∙map (Coeff.step d)
    module L = Loop.At (k .fst) (k .snd)
    module H = LES.Suspension ℤ/2 d
    module E = coHomRedℤ {ℓ' = ℓ-zero} {G = ℤ/2}
    back = ≃∙map (invEquiv∙ e)
    back′ = ≃∙map (invEquiv∙ e′)
  chart = v ∘∙ back′
  projected = q ∘∙ back
  module On (local : (u : T →∙ K d) → L.Raise.up (u ∘∙ ≃∙map e′) ∘∙ b ≡ diff u ∘∙ ≃∙map e) where
    private
      module Value (h : V →∙ K d) where
        u : T →∙ K d
        u = h ∘∙ chart
        point : (z : typ Y) → h .fst (v .fst z) ≡ u .fst (≃∙map e′ .fst z)
        point z i = h .fst (v .fst (≃∙→ret/sec∙ e′ .fst (~ i) .fst z))
        suspend : (z : Susp (typ Y)) → E.toSusp-coHomRed d h .fst (suspFun∙ (v .fst) .fst z) ≡ L.Raise.up (u ∘∙ ≃∙map e′) .fst z
        suspend north = refl
        suspend south = refl
        suspend (merid y i) j = k .fst (point y j) i
        computes : (x : typ S) → E.toSusp-coHomRed d h .fst (projected .fst x) ≡ diff u .fst x
        computes x = cong (E.toSusp-coHomRed d h .fst) (λ i → square i .fst (back .fst x)) ∙ suspend (b .fst (back .fst x))
          ∙ (λ i → local u i .fst (back .fst x)) ∙ cong (diff u .fst) (λ i → ≃∙→ret/sec∙ e .snd i .fst x)
    abstract
      read : (z : coHomRed d ℤ/2 V) → coHomFun∙ (suc d) projected (H.up .fst z) ≡ ST.map diff (coHomFun∙ d chart z)
      read = ST.elim (λ _ → ST.isSetPathImplicit) λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc d)) (funExt (Value.computes h)))
