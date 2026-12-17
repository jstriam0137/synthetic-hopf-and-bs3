{-# OPTIONS --safe --cubical --guardedness #-}
module FibreExtension where

-- A map on the lower stage extends across an n-dimensional stage
-- once it is constant on an n-connected cover of one fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetract; isOfHLevelPath')
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)

module Across (n : ℕ) {X Y S : Type₀}
  (f : X → Y) (conn : isConnectedFun n f) (y₀ : Y) (path : isConnected 2 Y)
  (a : S → fiber f y₀) (cover : isConnectedFun n a) where

  module At {Z : Type₀} (g : X → Z) (z : Z)
     (base : (s : S) → g (fst (a s)) ≡ z) where
    private
      R = Tr.hLevelTrunc (suc n) Z
      r : Z → R
      r = Tr.∣_∣ₕ
      v : (y : Y) → fiber f y → R
      v y u = r (g (fst u))
      Centre : Y → Type₀
      Centre y = Σ[ c ∈ R ] ((u : fiber f y) → c ≡ v y u)

      unique : (y : Y) → isProp (Centre y)
      unique y = isOfHLevelRetract 1
        (λ { (c , e) → (λ (_ : Unit) → c) , funExt e })
        (λ { (t , p) → t tt , funExt⁻ p }) (λ _ → refl)
        (isOfHLevelPrecomposeConnected 1 n (λ _ → R , Tr.isOfHLevelTrunc (suc n))
          (λ (_ : fiber f y) → tt) (isConnected→isConnectedFun n (conn y)) (v y))

      initial : Centre y₀
      initial = r z , Iso.inv (elim.isIsoPrecompose a n (λ u →
        (r z ≡ v y₀ u) , isOfHLevelPath' n (Tr.isOfHLevelTrunc (suc n)) _ _) cover)
        (λ s → cong r (sym (base s)))

      centre : (y : Y) → Centre y
      centre = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → y₀) 1
        (λ y → Centre y , unique y) (isConnectedPoint 1 path y₀)) (λ _ → initial)

      Q : Y → Type₀
      Q y = fiber r (fst (centre y))

      connected : (y : Y) → isConnected (suc n) (Q y)
      connected y = elim.isConnectedPrecompose r (suc n)
        (λ P → (λ s → Tr.elim (λ w → snd (P w)) s) , λ _ → refl) (fst (centre y))

      given : (x : X) → Q (f x)
      given x = g x , sym (snd (centre (f x)) (x , refl))

    Extension = Σ[ h ∈ (Y → Z) ] ((x : X) → h (f x) ≡ g x)

    abstract
      extend : {d : ℕ} → (n ≡ suc d) →
        Dimension ℓ-zero d X → Dimension ℓ-zero n Y → T.∥ Extension ∥₁
      extend {d} e dx dy = T.rec T.squash₁ (λ s →
        T.map (λ p → (fst ∘ s) , λ x → cong fst (p x))
          (dx (λ x → s (f x) ≡ given x) (λ x →
            subst (λ k → isConnected k (s (f x) ≡ given x)) e
              (isConnectedPath n (connected (f x)) (s (f x)) (given x)))))
        (dy Q connected)
