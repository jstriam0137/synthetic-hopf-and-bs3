{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CurriedSphericalSlantSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant
import HopfInvariantOne.Continuation.CurriedSphericalLoopCalibration as Coeff
import HopfInvariantOne.Continuation.CartesianLeftIncidenceFactor as Left
import HopfInvariantOne.Continuation.CurriedLeftSuspensionNaturality as Natural

private K = EM∙ ℤ/2

module At (X : Pointed₀) (p q : ℕ) where
  private
    SX = Susp∙ (typ X)
    S = S₊∙ q
    d = p + q
    e = ≃∙map (Coeff.step d)
    module C = Coeff.At p q
    module U = Left.Raise.On (e .fst) (e .snd)
    module L = Slant.At X p q
    module H = Slant.At SX (suc p) q
    module ΣH = LES.Suspension ℤ/2 p
    module ΣK = coHomRedℤ {ℓ' = ℓ-zero} {G = ℤ/2}

  module On (u : X →∙ (S →∙ K d ∙)) where
    private
      side = C.back⁺ .snd
      edge : (x : typ X) → PathP (λ j → side j ≡ side j)
        (cong (C.back⁺ .fst) (C.loop-map .fst .fst (u .fst x)))
        (Coeff.step p .fst .fst (C.back .fst (u .fst x)))
      edge x = doubleCompPath-filler (sym side) _ side
        ▷ cong (λ f → f .fst (u .fst x)) C.square

    abstract
      representative : C.back⁺ ∘∙ U.up u ≡ ΣK.toSusp-coHomRed p (C.back ∘∙ u)
      representative = →∙Homogeneous≡ (isHomogeneousEM (suc p))
        (funExt λ { north → side ; south → side ; (merid x i) j → edge x j i })

      calibrates : H.read ST.∣ Smash.uncurry (U.up u) ∣₂ ≡
        ΣH.up .fst (L.read ST.∣ Smash.uncurry u ∣₂)
      calibrates = cong ST.∣_∣₂
        (cong (C.back⁺ ∘∙_) (Iso.ret (Smash.adjunctionIso SX S (K (suc d))) (U.up u))
          ∙ representative
          ∙ cong (λ t → ΣK.toSusp-coHomRed p (C.back ∘∙ t))
              (sym (Iso.ret (Smash.adjunctionIso X S (K d)) u)))

  module Along {Y : Pointed₀} (v : S →∙ Y) (u : X →∙ (Y →∙ K d ∙)) where
    private
      module N = Natural.At {X = X} {S = S} {Y = Y} (e .fst) (e .snd)
      z = Smash.uncurry u ∘∙ (idfun∙ X ⋀→∙ v)
      a = N.Along.restricted v u
    abstract
      natural : H.Along.slant v ST.∣ Smash.uncurry (U.up u) ∣₂ ≡
        ΣH.up .fst (L.Along.slant v ST.∣ Smash.uncurry u ∣₂)
      natural = cong (λ h → H.read ST.∣ h ∣₂) (N.natural v u)
        ∙ On.calibrates a
        ∙ cong (λ h → ΣH.up .fst (L.read ST.∣ h ∣₂)) (Iso.sec (Smash.adjunctionIso X S (K d)) z)
