{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CurriedSphericalLoopCalibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso; invIso; isoInvInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙; ΩfunExtIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; EM→ΩEM+1-0ₖ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Continuation.PointedModTwoEMEquivalence as Rigid
import HopfInvariantOne.Continuation.ReaderSphereCupFactor as Factor

private K = EM∙ ℤ/2

step : (p : ℕ) → K p ≃∙ Ω (K (suc p))
step p = EM≃ΩEM+1 p , EM→ΩEM+1-0ₖ p

module At (p q : ℕ) where
  private
    S = S₊∙ q
    d = p + q
    M = (S →∙ K d ∙)
    M⁺ = (S →∙ K (suc d) ∙)
    c = Factor.At.coefficient-chart p q
    c⁺ = Factor.At.coefficient-chart (suc p) q
    ext = ΩfunExtIso S (K (suc d))

  back = ≃∙map (invEquiv∙ c)
  back⁺ = ≃∙map (invEquiv∙ c⁺)
  loop-map : M ≃∙ Ω M⁺
  loop-map = isoToEquiv (compIso (pre∘∙equiv {A = S} (step d)) (invIso ext)) ,
    cong (Iso.inv ext) (post∘∙ S (≃∙map (step d)) .snd)

  abstract
    square : Ω→ back⁺ ∘∙ ≃∙map loop-map ≡ ≃∙map (step p) ∘∙ back
    square = isoInvInjective (post∘∙equiv {C = Ω (K (suc p))} c) _ _
      (Rigid.At.unique p (compEquiv∙ c (compEquiv∙ loop-map (Ω≃∙ (invEquiv∙ c⁺)))) (step p)
       ∙ sym (∘∙-idˡ (≃∙map (step p)))
       ∙ cong (≃∙map (step p) ∘∙_) (sym (≃∙→ret/sec∙ c .fst))
       ∙ sym (∘∙-assoc (≃∙map (step p)) back (≃∙map c)))
