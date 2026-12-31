{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoefficientNormalization where

-- Coefficients in a fixed positive degree have exactly one
-- nonzero mod-two reduction. A test may be made after any equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import IntegralCoordinateKernel
import SphereReductionDomain

module At (k : ℕ) where
  open SphereReductionDomain.At k public using (Z; K; s)
  n = suc k

  abstract
    below : isProp (Z →∙ K k)
    below u v = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} k) (funExt λ x →
        cong (Tr.rec (hLevelEM ℤ/2 k) (fst u)) (isContr→isProp (isConnectedKn k) Tr.∣ x ∣ₕ Tr.∣ pt Z ∣ₕ)
        ∙ snd u ∙ sym (snd v)
        ∙ cong (Tr.rec (hLevelEM ℤ/2 k) (fst v)) (isContr→isProp (isConnectedKn k) Tr.∣ pt Z ∣ₕ Tr.∣ x ∣ₕ))

    level : isSet (Z →∙ K n)
    level = isOfHLevel→∙EM k 0 below

  abstract
    choose : {X : Type₀} (f : (Z →∙ K n) → X) → isEquiv f →
      (x : X) → ¬ (x ≡ f (const∙ _ _)) → f s ≡ x
    choose f e x nz with IntegralCoordinateKernel.At.two k (invEq (f , e) x)
    ... | inl z = Empty.rec (nz (sym (secEq (f , e) x) ∙ cong f
      (T.rec (level _ _) (λ t → t) (Iso.fun ST.PathIdTrunc₀Iso z))))
    ... | inr z = sym (cong f (T.rec (level _ _) (λ t → t) (Iso.fun ST.PathIdTrunc₀Iso z)))
      ∙ secEq (f , e) x
