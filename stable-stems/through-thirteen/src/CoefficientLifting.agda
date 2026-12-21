{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module CoefficientLifting where

-- A surjection on coefficients gives a connected map in the
-- corresponding degree. Thus maps on an n-dimensional type lift
-- in degree n without an assumption about its cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Fibration using (fiber≡)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; inhabited)
open import SyntheticGeometry.Cellular.DimensionFibrations using (connected-from-paths)

abstract
  from-loops : {A B : Type₀} (f : A → B) (a : A) (n : ℕ) →
    isConnected 2 A → isConnected 2 B →
    isConnectedFun n {A = a ≡ a} (cong f) → isConnectedFun (suc n) f
  from-loops {A} f a n c d e b = connected-from-paths n
    (T.map (λ p → a , p) (inhabited (isConnectedPath 1 d (f a) b)))
    (λ h k → subst (isConnected n) (sym (fiber≡ h k)) (at (fst h) (fst k) _))
    where
    at : (x y : A) → isConnectedFun n {A = x ≡ y} (cong f)
    at x y = T.rec2 (isPropΠ λ _ → isPropIsContr)
      (λ p q → subst2 (λ u v → isConnectedFun n {A = u ≡ v} (cong f)) p q e)
      (inhabited (isConnectedPath 1 c a x)) (inhabited (isConnectedPath 1 c a y))

module Along {G H : AbGroup ℓ-zero} (φ : AbGroupHom G H)
  (onto : (y : fst H) → T.∥ fiber (fst φ) y ∥₁) where
  ρ = inducedFun-EM φ
  abstract
    connected : (n : ℕ) → isConnectedFun (suc n) (ρ n)
    connected zero y = connected-from-paths 0 (onto y) λ _ _ → isContrUnit*
    connected (suc n) = from-loops (ρ (suc n)) (0ₖ (suc n)) (suc n)
      (isConnectedSubtr 2 n (subst (λ j → isConnected j (EM G (suc n))) (+-comm 2 n) (isConnectedEM _)))
      (isConnectedSubtr 2 n (subst (λ j → isConnected j (EM H (suc n))) (+-comm 2 n) (isConnectedEM _)))
      (isConnectedFunCancel (EM→ΩEM+1 {G = G} n) (cong (ρ (suc n))) n
        (isEquiv→isConnected _ (snd (EM≃ΩEM+1 n)) n)
        (transport (λ i → isConnectedFun (suc n)
          (λ x → EMFun-EM→ΩEM+1 {ϕ = φ} n x i))
          (isConnectedComp (EM→ΩEM+1 {G = H} n) (ρ n) (suc n)
            (isEquiv→isConnected _ (snd (EM≃ΩEM+1 n)) (suc n)) (connected n))))

    lifts : {X : Type₀} (n : ℕ) → Dimension ℓ-zero n X → (u : X → EM H n) →
      T.∥ Σ[ v ∈ (X → EM G n) ] (ρ n ∘ v ≡ u) ∥₁
    lifts n dim u = T.map (λ s → (λ x → fst (s x)) , funExt λ x → snd (s x))
      (dim (λ x → fiber (ρ n) (u x)) (λ x → connected n (u x)))
