{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralCoordinateKernel where

-- The only possible middle-degree term invisible over the original
-- parameter space is the new integral coordinate reduced modulo two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (fzero; fone)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import SphereReductionDomain
open ST using (∣_∣₂)

module At (k : ℕ) where
  open SphereReductionDomain.At k
  private module A = Sphere.Top (suc k)

  abstract
    restrict : (f g : Z →∙ K (suc k)) → ∣ f ∘∙ i ∣₂ ≡ ∣ g ∘∙ i ∣₂ → ∣ f ∣₂ ≡ ∣ g ∣₂
    restrict f g e = T.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc k)) (funExt
        (Tr.elim (λ x → isOfHLevelPath (3 + k) (hLevelEM ℤ/2 (suc k)) _ _)
          (λ x j → fst (r j) x))))) (Iso.fun ST.PathIdTrunc₀Iso e)

    two : (f : Z →∙ K (suc k)) → (∣ f ∣₂ ≡ 0ₕ∙ (suc k)) ⊎ (∣ f ∣₂ ≡ ∣ s ∣₂)
    two f = ℤ/2-elim {A = λ b → A.read x ≡ b → (∣ f ∣₂ ≡ 0ₕ∙ (suc k)) ⊎ (∣ f ∣₂ ≡ ∣ s ∣₂)} left right (A.read x) refl
      where
      x : coHomRed (suc k) ℤ/2 A.S
      x = ∣ f ∘∙ i ∣₂
      left : A.read x ≡ fzero → (∣ f ∣₂ ≡ 0ₕ∙ (suc k)) ⊎ (∣ f ∣₂ ≡ ∣ s ∣₂)
      left z = inl (restrict f (const∙ _ _)
        (isoFunInjective A.coordinate _ _ (z ∙ sym A.read-zero) ∙
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc k)) refl)))
      right : A.read x ≡ fone → (∣ f ∣₂ ≡ 0ₕ∙ (suc k)) ⊎ (∣ f ∣₂ ≡ ∣ s ∣₂)
      right t = inr (restrict f s (isoFunInjective A.coordinate _ _ (t ∙ sym A.read-one) ∙ sym reads))

  module Over (X : Pointed₀) (c : isConnected 3 (typ X)) where
    open Product X
    private
      abstract
        below : isProp (Z →∙ K k)
        below u v = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} k) (funExt λ x →
          cong (Tr.rec (hLevelEM ℤ/2 k) (fst u)) (isContr→isProp (isConnectedKn k) Tr.∣ x ∣ₕ Tr.∣ pt Z ∣ₕ)
          ∙ snd u ∙ sym (snd v)
          ∙ cong (Tr.rec (hLevelEM ℤ/2 k) (fst v)) (isContr→isProp (isConnectedKn k) Tr.∣ pt Z ∣ₕ Tr.∣ x ∣ₕ))

        level : isOfHLevel 3 (Z →∙ K (suc k))
        level = isOfHLevelSuc 2 (isOfHLevel→∙EM k 0 below)

    module Cases (P : coHomRed (suc k) ℤ/2 B → Type) (prop : (x : _) → isProp (P x))
      (zero : P (0ₕ∙ (suc k))) (hit : P ∣ s ∘∙ q ∣₂) where
      private
        abstract
          raw : (f : B →∙ K (suc k)) → f ∘∙ j ≡ const∙ _ _ → P ∣ f ∣₂
          raw f e = subst P (sym equal) (choose (two (family (pt X))))
            where
            family : typ X → Z →∙ K (suc k)
            family x = (λ z → fst f (x , z)) , λ i → fst (e i) x
            equal : ∣ f ∣₂ ≡ ∣ family (pt X) ∘∙ q ∣₂
            equal = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc k)) (funExt λ { (x , z) →
              cong (λ u → fst u z) (cong (Tr.rec level family) (isContr→isProp c Tr.∣ x ∣ₕ Tr.∣ pt X ∣ₕ)) }))
            choose : ((∣ family (pt X) ∣₂ ≡ 0ₕ∙ (suc k)) ⊎ (∣ family (pt X) ∣₂ ≡ ∣ s ∣₂)) →
              P ∣ family (pt X) ∘∙ q ∣₂
            choose (inl p) = subst P (sym (cong (coHomFun∙ (suc k) q) p ∙
              cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (suc k)) refl))) zero
            choose (inr p) = subst P (sym (cong (coHomFun∙ (suc k) q) p)) hit

      abstract
        kernel : (x : coHomRed (suc k) ℤ/2 B) → coHomFun∙ (suc k) j x ≡ 0ₕ∙ (suc k) → P x
        kernel = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → prop _))
          λ f e → T.rec (prop _) (raw f) (Iso.fun ST.PathIdTrunc₀Iso e)
