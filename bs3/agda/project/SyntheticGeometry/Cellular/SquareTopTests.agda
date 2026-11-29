{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.SquareTopTests where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.BoundaryCochains as BC

private
  variable ℓC ℓE ℓT ℓJ ℓD ℓL ℓA ℓU ℓV : Level

DiagonalSecond : {J : Type ℓJ} {D : Type ℓD} → (J → D) → (ℓA : Level)
  → Type (ℓ-max (ℓ-max ℓJ ℓD) (ℓ-suc ℓA))
DiagonalSecond {J = J} {D = D} v ℓA = (A : AbGroup ℓA) (z : EM A 4)
  (t : J → Path (z ≡ z) refl refl)
  → PT.∥ Σ[ h ∈ (D → Path (z ≡ z) refl refl) ] ((j : J) → h (v j) ≡ t j) ∥₁

module Fourth {C : Type ℓC} {E : Type ℓE} {T : Type ℓT} {J : Type ℓJ} {D : Type ℓD}
  (v : J → D) (r : E → T)
  (descent : (c : C) (Z : Pointed ℓA)
    → isConnected 4 (typ (Ω Z)) → isConnected 3 (typ (Ω (Ω Z)))
    → ((k : J → typ (Ω (Ω Z))) → PT.∥ Σ[ h ∈ (D → typ (Ω (Ω Z))) ] ((j : J) → h (v j) ≡ k j) ∥₁)
    → (k : E → typ (Ω Z)) → PT.∥ Σ[ h ∈ (T → typ (Ω Z)) ] k ≡ (λ x → h (r x)) ∥₁)
  (charts : PT.∥ C ∥₁) (lower : DiagonalSecond v ℓA) where
  fourth : {L : Type ℓL} (l : E → L) (base : E) (A : AbGroup ℓA)
    → MV.Tests.LoopRestrictionsSurject l r base (EM A 4)
  fourth l base A z k = PT.rec PT.squash₁
    (λ c → PT.map (λ { (h , p) → (λ _ → refl) , h ,
      (λ x → funExt⁻ p x ∙ lUnit (h (r x))) })
      (descent c (EM A 4 , z) connected loop-connected (lower A z) k)) charts
    where
    connected : isConnected 4 (z ≡ z)
    connected = isConnectedPath 4 (isConnectedEM {G' = A} 4) z z
    loop-connected : isConnected 3 (Path (z ≡ z) refl refl)
    loop-connected = isConnectedPath 3 connected refl refl

module Third {C : Type ℓC} {T : Type ℓT} {U : Type ℓU} {V : Type ℓV}
  (u : U → T) (v : V → T)
  (joint : (c : C) (X : Pointed ℓA)
    → isConnected 4 (typ X) → isConnected 3 (typ (Ω X))
    → (g : T → typ X) → Path (U → typ X) (λ x → g (u x)) (λ _ → pt X)
    → Path (V → typ X) (λ y → g (v y)) (λ _ → pt X) → PT.∥ g ≡ (λ _ → pt X) ∥₁)
  (charts : PT.∥ C ∥₁) {J : Type ℓJ} (a : J → U) (b : J → V)
  (square : (j : J) → u (a j) ≡ v (b j)) where
  projection : P.Pushout a b → T
  projection (P.inl x) = u x
  projection (P.inr y) = v y
  projection (P.push j i) = square j i
  third : {L : Type ℓL} → D.Dimension ℓA 2 L → (l : P.Pushout a b → L)
    → (base : P.Pushout a b) → (A : AbGroup ℓA)
    → MV.Tests.NullRestrictions l projection base (EM A 3)
  third dimension l base A f g compatible = PT.rec PT.squash₁
    (λ c → PT.rec PT.squash₁ (λ cmp → PT.rec PT.squash₁ (finish c cmp)
      (BC.dimension-null 2 dimension (EM∙ A 3) (isConnectedEM {G' = A} 3) f)) compatible) charts
    where
    connected : isConnected 4 (EM A 3)
    connected = isConnectedEM {G' = A} 3
    loop-connected : isConnected 3 (typ (Ω (EM∙ A 3)))
    loop-connected = isConnectedPath 3 connected _ _
    finish : (c : C) → ((x : P.Pushout a b) → f (l x) ≡ g (projection x))
      → (λ _ → pt (EM∙ A 3)) ≡ f
      → PT.∥ (((x : _) → f (l base) ≡ f x) × ((y : T) → g (projection base) ≡ g y)) ∥₁
    finish c cmp p = PT.map
      (λ q → (λ x → sym (funExt⁻ p (l base)) ∙ funExt⁻ p x) ,
        (λ y → funExt⁻ q (projection base) ∙ sym (funExt⁻ q y)))
      (joint c (EM∙ A 3) connected loop-connected g
        (funExt λ x → sym (cmp (P.inl x)) ∙ sym (funExt⁻ p (l (P.inl x))))
        (funExt λ y → sym (cmp (P.inr y)) ∙ sym (funExt⁻ p (l (P.inr y)))))
