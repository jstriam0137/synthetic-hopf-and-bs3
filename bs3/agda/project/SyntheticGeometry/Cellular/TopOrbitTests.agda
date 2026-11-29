{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.TopOrbitTests where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.CohomologyContraction as CC

private
  variable
    ℓX ℓY ℓJ ℓU ℓV ℓL ℓW ℓC : Level

dimension-null-at : {X : Type ℓX} {Y : Type ℓY} (d : ℕ)
  → D.Dimension ℓY d X → isConnected (suc (suc d)) Y
  → (x₀ : X) (f : X → Y) → PT.∥ ((x : X) → f x₀ ≡ f x) ∥₁
dimension-null-at d dim con x₀ f =
  dim (λ x → f x₀ ≡ f x) (λ x → isConnectedPath (suc d) con (f x₀) (f x))

module DoublePushout {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  {L : Type ℓL} {W : Type ℓW} (u : J → U) (v : J → V) (j : J)
  (l : P.Pushout u v → L) (r : P.Pushout u v → W) (base : P.Pushout u v)
  (du : D.Dimension ℓC 3 U) (dv : D.Dimension ℓC 3 V)
  (dl : D.Dimension ℓC 2 L) (dw : D.Dimension ℓC 3 W) where

  null-legs : (Z : Type ℓC) → isConnected 5 Z → MV.Tests.NullRestrictions l r base Z
  null-legs Z con f g _ = PT.rec PT.squash₁
    (λ a → PT.map (λ b → a , b) (dimension-null-at 3 dw con (r base) g))
    (dimension-null-at 2 dl (isConnectedSubtr 4 1 con) (l base) f)

  fifth-from-third-difference :
    ((G : AbGroup ℓC) (z : EM G 5)
      → MV.Tests.LoopRestrictionsSurject u v j (z ≡ z))
    → CC.PushoutTests.Test l r base ℓC 5
  fifth-from-third-difference sur G =
    null-legs (EM G 5) (isConnectedSubtr 5 1 (isConnectedEM {G' = G} 5)) , difference
    where
    difference : MV.Tests.LoopRestrictionsSurject l r base (EM G 5)
    difference z k = PT.map
      (λ h → (λ _ → refl) , (λ _ → k (P.inl (u j))) ,
        (λ x → sym (h x) ∙ lUnit (k (P.inl (u j)))))
      (MV.Tests.mayer-vietoris-null u v j (z ≡ z) zero-legs (sur G z) k)
      where
      loops-connected : isConnected 5 (z ≡ z)
      loops-connected = isConnectedPath 5 (isConnectedEM {G' = G} 5) z z
      zero-legs : MV.Tests.NullRestrictions u v j (z ≡ z)
      zero-legs f g _ = PT.rec PT.squash₁
        (λ a → PT.map (λ b → a , b) (dimension-null-at 3 dv loops-connected (v j) g))
        (dimension-null-at 3 du loops-connected (u j) f)

  fourth-from-third-extension :
    ((G : AbGroup ℓC) → MV.Tests.LoopRestrictionsSurject l r base (EM G 4))
    → CC.PushoutTests.Test l r base ℓC 4
  fourth-from-third-extension extend G = null-legs (EM G 4) (isConnectedEM {G' = G} 4) , extend G
