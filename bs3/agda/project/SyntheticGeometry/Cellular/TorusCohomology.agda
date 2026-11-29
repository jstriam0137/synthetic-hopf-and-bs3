{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.TorusCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM≃ΩEM+1; EM≃ΩEM+1∙; isConnectedEM)
import Cubical.HITs.S1 as C
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import SyntheticGeometry.Cellular.HomotopyDimension as D

private
  variable
    ℓ ℓA ℓB : Level

Torus : Type₀
Torus = C.S¹ × C.S¹

abstract
  loop-at-loop : (Z : Pointed ℓ) (p : typ (Ω Z)) → (p ≡ p) ≃ typ (Ω (Ω Z))
  loop-at-loop Z p = compEquiv (congEquiv (compPathlEquiv (sym p)))
    (compEquiv (compPathlEquiv (sym (lCancel p))) (compPathrEquiv (lCancel p)))
  
  circle-maps-to-loops : (Z : Pointed ℓ)
    → (C.S¹ → typ (Ω Z)) ≃ (typ (Ω Z) × typ (Ω (Ω Z)))
  circle-maps-to-loops Z = compEquiv (isoToEquiv C.IsoFunSpaceS¹)
    (Σ-cong-equiv-snd (loop-at-loop Z))
  
  function-product : {A : Type ℓA} {B : Type ℓB}
    → (C.S¹ → A × B) ≃ ((C.S¹ → A) × (C.S¹ → B))
  function-product {A = A} {B = B} = isoToEquiv isom
    where
    isom : Iso (C.S¹ → A × B) ((C.S¹ → A) × (C.S¹ → B))
    Iso.fun isom f = (λ x → fst (f x)) , (λ x → snd (f x))
    Iso.inv isom (f , g) x = f x , g x
    Iso.sec isom _ = refl
    Iso.ret isom _ = refl
  
  coordinates : (Z : Pointed ℓ) → (Torus → typ (Ω Z))
    ≃ ((typ (Ω Z) × typ (Ω (Ω Z))) × (typ (Ω (Ω Z)) × typ (Ω (Ω (Ω Z)))))
  coordinates Z = compEquiv (isoToEquiv curry-iso)
    (compEquiv (equivΠCod λ _ → circle-maps-to-loops Z)
      (compEquiv function-product (≃-× (circle-maps-to-loops Z) (circle-maps-to-loops (Ω Z)))))
    where
    curry-iso : Iso (Torus → typ (Ω Z)) (C.S¹ → C.S¹ → typ (Ω Z))
    Iso.fun curry-iso f x y = f (x , y)
    Iso.inv curry-iso f (x , y) = f x y
    Iso.sec curry-iso _ = refl
    Iso.ret curry-iso _ = refl

module Coefficients (G : AbGroup ℓ) where
  Y : Pointed ℓ
  Y = EM∙ G 3

  abstract
    coefficient-loops : fst G ≃ typ (Ω (Ω (Ω Y)))
    coefficient-loops = compEquiv (EM≃ΩEM+1 {G = G} 0)
      (compEquiv (pathToEquiv (cong (λ X → typ (Ω X)) (EM≃ΩEM+1∙ {G = G} 1)))
        (pathToEquiv (cong (λ X → typ (Ω (Ω X))) (EM≃ΩEM+1∙ {G = G} 2))))

  coefficient : (Torus → typ (Ω Y)) → fst G
  coefficient f = invEq coefficient-loops (snd (snd (fst (coordinates Y) f)))

  single : fst G → Torus → typ (Ω Y)
  single a = invEq (coordinates Y) ((refl , refl) , (refl , fst coefficient-loops a))

  first-connected : isConnected 2 (typ (Ω Y))
  first-connected = isConnectedPath 2 (isConnectedSubtr 3 1 (isConnectedEM {G' = G} 3)) (pt Y) (pt Y)
  second-connected : isConnected 2 (typ (Ω (Ω Y)))
  second-connected = isConnectedPath 2 (isConnectedPath 3 (isConnectedEM {G' = G} 3) (pt Y) (pt Y)) refl refl

  normalization : (f : Torus → typ (Ω Y)) → PT.∥ single (coefficient f) ≡ f ∥₁
  normalization f = PT.map
    (λ p → cong (invEq (coordinates Y)) p ∙ retEq (coordinates Y) f)
    (normalize-coordinates (fst (coordinates Y) f))
    where
    normalize-coordinates :
      (z : (typ (Ω Y) × typ (Ω (Ω Y))) × (typ (Ω (Ω Y)) × typ (Ω (Ω (Ω Y)))))
      → PT.∥ (((refl , refl) , (refl , fst coefficient-loops
          (invEq coefficient-loops (snd (snd z))))) ≡ z) ∥₁
    normalize-coordinates ((a , b) , (c , d)) = PT.rec PT.squash₁
      (λ p → PT.rec PT.squash₁
        (λ q → PT.map (λ r i → (p i , q i) , (r i , secEq coefficient-loops d i))
          (D.inhabited (isConnectedPath 1 second-connected refl c)))
        (D.inhabited (isConnectedPath 1 second-connected refl b)))
      (D.inhabited (isConnectedPath 1 first-connected refl a))

  coefficient-single : (a : fst G) → coefficient (single a) ≡ a
  coefficient-single a = cong (λ z → invEq coefficient-loops (snd (snd z)))
    (secEq (coordinates Y) ((refl , refl) , (refl , fst coefficient-loops a)))
    ∙ retEq coefficient-loops a

  classes : ST.∥ (Torus → typ (Ω Y)) ∥₂ ≃ fst G
  classes = isoToEquiv isom
    where
    isom : Iso ST.∥ (Torus → typ (Ω Y)) ∥₂ (fst G)
    Iso.fun isom = ST.rec (AbGroupStr.is-set (snd G)) coefficient
    Iso.inv isom a = ST.∣ single a ∣₂
    Iso.sec isom = coefficient-single
    Iso.ret isom = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂) (normalization f))
