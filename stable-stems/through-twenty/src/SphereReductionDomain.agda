{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereReductionDomain where

-- An integral coordinate has no mod-two cohomology in the
-- immediately following degree. This remains true relatively
-- on taking its product with a 2-connected parameter space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (<→≢; _≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
open ST using (∣_∣₂)

module At (k : ℕ) where
  private module A = Initial k using (fundamental; other-degree)
  Z = coHomK-ptd (suc k)
  K = EM∙ ℤ/2
  i : S₊∙ (suc k) →∙ Z
  i = Tr.∣_∣ , refl
  s : Z →∙ K (suc k)
  s = Tr.rec (hLevelEM ℤ/2 (suc k)) (fst A.fundamental) , snd A.fundamental

  private
    abstract
      below : isProp (Z →∙ K k)
      below u v = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} k) (funExt λ x →
        cong (Tr.rec (hLevelEM ℤ/2 k) (fst u)) (isContr→isProp (isConnectedKn k) Tr.∣ x ∣ₕ Tr.∣ pt Z ∣ₕ)
        ∙ snd u ∙ sym (snd v)
        ∙ cong (Tr.rec (hLevelEM ℤ/2 k) (fst v)) (isContr→isProp (isConnectedKn k) Tr.∣ pt Z ∣ₕ Tr.∣ x ∣ₕ))

      level : isOfHLevel 3 (Z →∙ K (2 + k))
      level = isOfHLevel→∙EM (suc k) 1 (isOfHLevel→∙EM k 0 below)

  abstract
    reads : ∣ s ∘∙ i ∣₂ ≡ ∣ A.fundamental ∣₂
    reads = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)

    gap : (f : Z →∙ K (2 + k)) → ∣ f ∣₂ ≡ 0ₕ∙ (2 + k)
    gap f = T.rec (ST.squash₂ _ _) (λ e → cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM _) (funExt (Tr.elim
        (λ x → isOfHLevelPath' (3 + k) (hLevelEM ℤ/2 (2 + k)) _ _)
        (λ x j → fst (e j) x)))))
      (Iso.fun ST.PathIdTrunc₀Iso (A.other-degree (suc k) (λ q → <→≢ {m = 2 + k} (0 , refl) (sym q)) ∣ f ∘∙ i ∣₂))

  module Product (X : Pointed₀) where
    B : Pointed₀
    B = (typ X × typ Z) , (pt X , pt Z)
    j : X →∙ B
    j = (λ x → x , pt Z) , refl
    p : B →∙ X
    p = fst , refl
    q : B →∙ Z
    q = snd , refl

    abstract
      low : (d : ℕ) → d ≤ k → (x : coHomRed d ℤ/2 B) → coHomFun∙ d j x ≡ 0ₕ∙ d → x ≡ 0ₕ∙ d
      low d (m , e) = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
        λ f t → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d)
          (funExt λ { (x , z) → cong (Tr.rec (hLevelEM ℤ/2 d) (λ v → fst f (x , v)))
            (isContr→isProp h Tr.∣ z ∣ₕ Tr.∣ pt Z ∣ₕ) }))
          ∙ cong (coHomFun∙ d p) t
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d) refl)
        where
        h : isConnected (2 + d) (typ Z)
        h = isConnectedSubtr (2 + d) m
          (subst (λ j → isConnected j (typ Z)) (sym (Cubical.Data.Nat.+-suc m (suc d)
            ∙ cong suc (Cubical.Data.Nat.+-suc m d) ∙ cong (λ j → 2 + j) e)) (isConnectedKn k))

    module Connected (c : isConnected 3 (typ X)) where
      private
        abstract
          zero : (f : B →∙ K (2 + k)) → f ∘∙ j ≡ const∙ _ _ → ∣ f ∣₂ ≡ 0ₕ∙ (2 + k)
          zero f e = T.rec (ST.squash₂ _ _) (λ h → cong ∣_∣₂
            (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (2 + k)) (funExt λ { (x , z) →
              cong (λ u → fst u z) (equal x ∙ h) })))
            (Iso.fun ST.PathIdTrunc₀Iso (gap (family (pt X))))
            where
            family : typ X → Z →∙ K (2 + k)
            family x = (λ z → fst f (x , z)) , λ i → fst (e i) x
            equal : (x : typ X) → family x ≡ family (pt X)
            equal x = cong (Tr.rec level family) (isContr→isProp c Tr.∣ x ∣ₕ Tr.∣ pt X ∣ₕ)

      abstract
        detects : (x : coHomRed (2 + k) ℤ/2 B) → coHomFun∙ (2 + k) j x ≡ 0ₕ∙ (2 + k) → x ≡ 0ₕ∙ (2 + k)
        detects = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
          λ f e → T.rec (ST.squash₂ _ _) (zero f) (Iso.fun ST.PathIdTrunc₀Iso e)
