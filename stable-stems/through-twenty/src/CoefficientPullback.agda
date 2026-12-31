{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoefficientPullback where

-- Precomposition by reduction classifies maps to the binary coefficient
-- space in its defining degree. Connectivity gives injectivity on actual
-- pointed maps and the two cohomology classes give an explicit section.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Foundations.Equiv using (fiber; isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using
  (isConnected; isConnectedFun; isConnectedPath; isConnectedSubtr'; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import SuspendedProjectiveClass using (K)
import SphereReductionDomain
import CoefficientNormalization
import IntegralCoordinateKernel
import IntegralReductionFibre

private
  module Binary {Z X : Pointed₀} (s : Z →∙ X) (level : isSet (Z →∙ X))
    (two : (g : Z →∙ X) → (ST.∣ g ∣₂ ≡ ST.∣ const∙ Z X ∣₂) ⊎ (ST.∣ g ∣₂ ≡ ST.∣ s ∣₂))
    (cancel : (f g : X →∙ X) → f ∘∙ s ≡ g ∘∙ s → f ≡ g) where
    pull : (X →∙ X) → Z →∙ X
    pull f = f ∘∙ s

    abstract
      path : {f g : Z →∙ X} → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂ → f ≡ g
      path h = T.rec (level _ _) (λ e → e) (Iso.fun ST.PathIdTrunc₀Iso h)

    section : (g : Z →∙ X) → fiber pull g
    section g with two g
    ... | inl z = const∙ _ _ , constantPointed≡ (pull (const∙ X X)) refl ∙ sym (path z)
    ... | inr z = idfun∙ X , ∘∙-idʳ s ∙ sym (path z)

    abstract
      equiv : isEquiv pull
      equiv = isoToIsEquiv (iso pull (λ g → fst (section g))
        (λ g → snd (section g)) (λ f → cancel (fst (section (pull f))) f (snd (section (pull f)))))

module At (k : ℕ) where
  module I = SphereReductionDomain.At (suc k)
  private
    n = 2 + k
    X = K n

    abstract
      at-base : isConnected (suc n) (typ (fiber∙ I.s))
      at-base = T.rec isPropIsContr (λ p →
        subst (λ Z → isConnected (suc n) (typ Z)) p (isConnectedKn (suc k)))
        (IntegralReductionFibre.At.kernel k)

  abstract
    connected : isConnectedFun (suc n) (fst I.s)
    connected y = Tr.rec isPropIsContr
      (λ p → subst (λ u → isConnected (suc n) (fiber (fst I.s) u)) p at-base)
      (fst (isConnectedPath 1 (isConnectedSubtr' (suc k) 2 (isConnectedEM {G' = ℤ/2} n)) (pt X) y))

    injective : (f g : X →∙ X) → f ∘∙ I.s ≡ g ∘∙ I.s → f ≡ g
    injective f g e = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
      (funExt (Iso.inv lift-path (λ x j → fst (e j) x)))
      where
      lift-path : Iso ((x : typ X) → fst f x ≡ fst g x)
        ((z : typ I.Z) → fst f (fst I.s z) ≡ fst g (fst I.s z))
      lift-path = elim.isIsoPrecompose (fst I.s) (suc n)
        (λ x → (fst f x ≡ fst g x) , isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _) connected

    equivalence : isEquiv (λ (f : K (2 + k) →∙ K (2 + k)) → f ∘∙ I.s)
    equivalence = Binary.equiv I.s (CoefficientNormalization.At.level (suc k))
      (IntegralCoordinateKernel.At.two (suc k)) injective
