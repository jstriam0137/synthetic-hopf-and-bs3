{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CohomologyCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.Foundations.Univalence using (ua-gluePath)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; flipΩPath)
open import Cubical.Homotopy.Group.Base using (Ω→SphereMapId2; IsoΩSphereMap)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
import Cubical.ZCohomology.GroupStructure as Z
import ChangeCoefficients as Change
import OddJames

-- Coordinates with coefficients in a pointed type Y are read by
-- postcomposing one fixed integral class with a coefficient map.
Classes : Type₀ → Pointed₀ → Type₀
Classes X Y = S.∥ (X → typ Y) ∥₂

module _ {X : Type₀} (n : ℕ) (c : X → coHomK n) (Y : Pointed₀) where
  realize : (coHomK-ptd n →∙ Y) → Classes X Y
  realize f = S.∣ fst f ∘ c ∣₂

  Coordinates : Type₀
  Coordinates = isEquiv realize

-- It is enough to recognize the coordinate after an injective test.
detect : {X Y Z : Type₀} (f : X → Y) (g : Y → Z)
  → ((a b : Y) → g a ≡ g b → a ≡ b) → isEquiv (g ∘ f) → isEquiv f
detect f g mono e = isoToIsEquiv (iso f (λ b → invEq h (g b))
  (λ b → mono _ b (secEq h _)) (retEq h))
  where
  h = g ∘ f , e

transport-coordinates : {X Y : Type₀} (e : X ≃ Y) (n : ℕ) (c : Y → coHomK n) (K : Pointed₀)
  → Coordinates n c K → Coordinates n (c ∘ fst e) K
transport-coordinates e n c K p = snd (compEquiv (realize n c K , p) (isoToEquiv (S.setTruncIso pre)))
  where
  pre : Iso (_ → typ K) (_ → typ K)
  Iso.fun pre f = f ∘ fst e
  Iso.inv pre g = g ∘ invEq e
  Iso.sec pre g = funExt λ x → cong g (retEq e x)
  Iso.ret pre f = funExt λ y → cong f (secEq e y)

module With (A : AbGroup ℓ-zero) where
  private
    loops : (d n : ℕ) → ((Ω^ d) (EM∙ A (d + n))) ≡ EM∙ A n
    loops zero n = refl
    loops (suc d) n = flipΩPath d
      ∙ cong (Ω^ d) (sym (EM≃ΩEM+1∙ {G = A} (d + n))) ∙ loops d n

  sphere : (d n : ℕ) → (S₊∙ d →∙ EM∙ A (d + n) ∙) ≡ EM∙ A n
  sphere d n = sym (ua∙ (isoToEquiv (IsoΩSphereMap d)) (Ω→SphereMapId2 d)) ∙ loops d n

  module At (m : ℕ) where
    Y = EM∙ A (suc m)
    Zm = coHomK-ptd (suc m)

    -- The change of basepoint used in OddJames is translation.
    abstract
      compute : (X : Pointed₀) (y : typ Y) (p : X →∙ (typ Y , y)) (q : X →∙ Y)
        → ((x : typ X) → fst p x ≡ E._+ₖ_ {G = A} {n = suc m} (fst q x) y)
        → fst (OddJames.Letters.slide X A m y) p ≡ q
      compute X y p q step = fromPathP (λ i → path (~ i))
        where
        hom : isHomogeneous Y
        hom = isHomogeneousEM {G = A} (suc m)
        path : PathP (λ i → X →∙ hom y i) q p
        path = →∙HomogeneousPathP {A∙ = X} {A∙' = X} {f∙ = q} {g∙ = p} refl (hom y)
          (λ z → sym (hom y) ∙ hom z)
          (λ i x → ua-gluePath (isoToEquiv (E.addIso {G = A} (suc m) y)) (sym (step x)) i)

      add : (f : Zm →∙ Y) (x y : typ Zm) →
        fst f (Z._+ₖ_ {n = suc m} x y) ≡ E._+ₖ_ {G = A} {n = suc m} (fst f x) (fst f y)
      add f x y = cong (λ k → fst k y) (Change.On.Map.law A m f x)
