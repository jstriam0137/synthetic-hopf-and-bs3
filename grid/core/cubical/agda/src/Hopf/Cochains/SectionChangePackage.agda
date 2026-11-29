{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.SectionChangePackage where

-- Elaborate the functorial equivalence package on neutral section types.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

module Construction {ℓ : Level} (D : Type ℓ)
  (S T : (D → Type ℓ) → Type ℓ → Type ℓ)
  (cs : (U : D → Type ℓ) {X : Type ℓ} → X → S U X)
  (ct : (U : D → Type ℓ) {X : Type ℓ} → X → T U X)
  (rs : {U V : D → Type ℓ} → ((p : D) → U p → V p) →
    {X : Type ℓ} → S V X → S U X)
  (rt : {U V : D → Type ℓ} → ((p : D) → U p → V p) →
    {X : Type ℓ} → T V X → T U X)
  (ps : {X Y : Type ℓ} → (U : D → Type ℓ) → (X → Y) → S U X → S U Y)
  (pt : {X Y : Type ℓ} → (U : D → Type ℓ) → (X → Y) → T U X → T U Y) where

  record Package : Type (ℓ-suc ℓ) where
    field
      cochainEquiv : (U : D → Type ℓ) (X : Type ℓ) → S U X ≃ T U X
      constant : (U : D → Type ℓ) (X : Type ℓ) (x : X) →
        equivFun (cochainEquiv U X) (cs U x) ≡ ct U x
      restriction : {U V : D → Type ℓ} (j : (p : D) → U p → V p)
        (X : Type ℓ) (s : S V X) →
        equivFun (cochainEquiv U X) (rs j s) ≡ rt j (equivFun (cochainEquiv V X) s)
      postcomposition : (U : D → Type ℓ) (X Y : Type ℓ) (h : X → Y)
        (s : S U X) → equivFun (cochainEquiv U Y) (ps U h s)
          ≡ pt U h (equivFun (cochainEquiv U X) s)
  open Package public

module Identity {ℓ : Level} (D : Type ℓ)
  (S : (D → Type ℓ) → Type ℓ → Type ℓ)
  (c : (U : D → Type ℓ) {X : Type ℓ} → X → S U X)
  (r : {U V : D → Type ℓ} → ((p : D) → U p → V p) →
    {X : Type ℓ} → S V X → S U X)
  (p : {X Y : Type ℓ} → (U : D → Type ℓ) → (X → Y) → S U X → S U Y) where
  module Q = Construction D S S c c r r p p

  identity : Q.Package
  Q.cochainEquiv identity U X = idEquiv _
  Q.constant identity U X x = refl
  Q.restriction identity j X s = refl
  Q.postcomposition identity U X Y h s = refl
