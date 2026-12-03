{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCounitEMNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv; idEquiv; compEquiv)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (suspFun∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; isEquivΩ→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Coh
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-loop-equivalence)
open import HopfInvariantOne.Geometry.SuspensionEvaluation using (inverse-loop)
open import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap using (desuspend)
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as Nat

private
  K = EM∙ ℤ/2
  unloop : (d : ℕ) → Ω (K (suc d)) →∙ K d
  unloop d = ≃∙map (inverse-loop d)
  one-up : (d : ℕ) → Coh.Suspension.up ℤ/2 d .fst ST.∣ unloop d ∣₂ ≡ ST.∣ C.counit (K (suc d)) ∣₂
  one-up d = cong ST.∣_∣₂ (as-adjoint ∙ cong (Iso.fun ΩSuspAdjointIso) (≃∙→ret/sec∙ e .snd))
    where
    e = standard-loop-equivalence d
    as-adjoint : coHomRedℤ.toSusp-coHomRed {G = ℤ/2} d (unloop d) ≡
      Iso.fun ΩSuspAdjointIso (≃∙map e ∘∙ unloop d)
    as-adjoint = →∙Homogeneous≡ (isHomogeneousEM (suc d))
      (funExt λ { north → refl ; south → refl ; (merid a i) → refl })
  one-down : {X : Pointed₀} (d : ℕ) (f : X →∙ Ω (K (suc d))) →
    Coh.Suspension.down ℤ/2 d .fst ST.∣ C.counit (K (suc d)) ∘∙ suspFun∙ (f .fst) ∣₂ ≡ ST.∣ unloop d ∘∙ f ∣₂
  one-down d f = cong (Coh.Suspension.down ℤ/2 d .fst)
    (cong (coHomFun∙ (suc d) (suspFun∙ (f .fst))) (sym (one-up d))
    ∙ Coh.Suspension.up-natural ℤ/2 d f ST.∣ unloop d ∣₂)
    ∙ Coh.Suspension.down-up ℤ/2 d ST.∣ unloop d ∘∙ f ∣₂

coefficient : (r d : ℕ) → L.loopObject r (K (r + d)) →∙ K d
coefficient zero d = idfun∙ (K d)
coefficient (suc r) d = coefficient r d ∘∙ L.loopArrow r (unloop (r + d))

normalized : (r d : ℕ) → desuspend r d (L.loopObject r (K (r + d))) .fst ST.∣ L.iterated-counit r (K (r + d)) ∣₂ ≡ ST.∣ coefficient r d ∣₂
normalized zero d = refl
normalized (suc r) d = cong (desuspend r d X .fst) (one-down n u)
  ∙ cong (λ h → desuspend r d X .fst ST.∣ h ∣₂) (Nat.counit-natural r (unloop n))
  ∙ sym (Nat.down-natural r d f ST.∣ L.iterated-counit r (K n) ∣₂)
  ∙ cong (coHomFun∙ d f) (normalized r d)
  where
  n = r + d
  X = L.loopObject r (Ω (K (suc n)))
  u = L.iterated-counit r (Ω (K (suc n)))
  f = L.loopArrow r (unloop n)

on-representative : {X : Pointed₀} (r d : ℕ) (f : X →∙ L.loopObject r (K (r + d))) →
  desuspend r d X .fst ST.∣ L.iterated-counit r (K (r + d)) ∘∙ L.suspendArrow r f ∣₂ ≡ ST.∣ coefficient r d ∘∙ f ∣₂
on-representative r d f = sym (Nat.down-natural r d f ST.∣ L.iterated-counit r _ ∣₂)
  ∙ cong (coHomFun∙ d f) (normalized r d)

private
  loop-preserves : {A B : Pointed₀} (r : ℕ) (f : A →∙ B) → isEquiv (f .fst) → isEquiv (L.loopArrow r f .fst)
  loop-preserves zero f e = e
  loop-preserves (suc r) f e = loop-preserves r (Ω→ f) (isEquivΩ→ f e)

coefficient-is-equiv : (r d : ℕ) → isEquiv (coefficient r d .fst)
coefficient-is-equiv zero d = idEquiv _ .snd
coefficient-is-equiv (suc r) d = compEquiv
  (L.loopArrow r (unloop (r + d)) .fst , loop-preserves r (unloop (r + d)) (inverse-loop (r + d) .fst .snd))
  (coefficient r d .fst , coefficient-is-equiv r d) .snd
