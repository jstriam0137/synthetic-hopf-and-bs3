{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSphereFirstRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Structures.Pointed using (pointed-sip)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω≃∙)
open import Cubical.Homotopy.Group.Base using (Ω→SphereMap∙; isEquiv-Ω→SphereMap)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-loop-equivalence)
import HopfInvariantOne.Geometry.SphereInitialEMStage as First
import HopfInvariantOne.Geometry.SmashMapping as Smash

private K = EM∙ ℤ/2

abstract
  iter : (q d : ℕ) → K d ≃∙ (Ω^ q) (K (q + d))
  iter zero d = idEquiv∙ (K d)
  iter (suc q) d = compEquiv∙ (standard-loop-equivalence d) (Ω≃∙
    (subst (λ k → K (suc d) ≃∙ (Ω^ q) (K k)) (+-suc q d) (iter q (suc d))))

  target-chart : (q d : ℕ) → K d ≡ (S₊∙ q →∙ K (q + d) ∙)
  target-chart q d = pointed-sip _ _ (compEquiv∙ (iter q d)
    ((_ , isEquiv-Ω→SphereMap q) , Ω→SphereMap∙ q .snd))

-- All reduced mod-two restrictions along the first fiber vanish after
-- smashing its projection with the identity of an actual sphere.
module At (n q d : ℕ) where
  private
    module I = First.Initial n
    X = S₊∙ (suc n)
    F = I.S.next
    Y = S₊∙ q
    Z = K (q + d)
    incl = I.S.projection ⋀→∙ idfun∙ Y

    Kills : Pointed₀ → Type₀
    Kills T = (u : X →∙ T) → PT.∥ u ∘∙ I.S.projection ≡ const∙ F T ∥₁
    at-EM : Kills (K d)
    at-EM u = Iso.fun ST.PathIdTrunc₀Iso (I.restriction-zero d ST.∣ u ∣₂)
    on-curried : Kills (Y →∙ Z ∙)
    on-curried = subst Kills (target-chart q d) at-EM

  abstract
    smash-restriction : (u : X ⋀∙ Y →∙ Z)
      → PT.∥ u ∘∙ incl ≡ const∙ (F ⋀∙ Y) Z ∥₁
    smash-restriction u = PT.map (λ null →
      cong (_∘∙ incl) (sym (Iso.sec (Smash.adjunctionIso X Y Z) u))
      ∙ Smash.uncurry-precompose {A = F} {A' = X} {B = Y} {C = Z} I.S.projection curried
      ∙ cong (Smash.uncurry {A = F} {B = Y} {C = Z}) null
      ∙ Smash.uncurry-constant F Y Z) (on-curried curried)
      where
      curried : X →∙ (Y →∙ Z ∙)
      curried = Iso.inv (Smash.adjunctionIso X Y Z) u
