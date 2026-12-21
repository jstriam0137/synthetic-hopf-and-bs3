{-# OPTIONS --safe --cubical --guardedness #-}
module CharacteristicCone where

-- A characteristic sphere need only cover the fibre through the dimension
-- of the upper stage. Its attaching cone then dominates that stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetract; isOfHLevelPath')
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)

module Across (n : ℕ) {X Y S : Type₀}
  (f : X → Y) (conn : isConnectedFun n f) (y₀ : Y) (path : isConnected 2 Y)
  (a : S → fiber f y₀) (cover : isConnectedFun n a) where

  -- Dependent version of FibreExtension. The centre of each truncated
  -- fibre is unique and hence propagates from y₀ to all of Y.
  module At (Z : Y → Type₀) (g : (x : X) → Z (f x)) (z : Z y₀)
     (base : (s : S) → PathP (λ i → Z (snd (a s) i)) (g (fst (a s))) z) where
    private
      R : Y → Type₀
      R y = Tr.hLevelTrunc (suc n) (Z y)
      r : (y : Y) → Z y → R y
      r _ = Tr.∣_∣ₕ
      v : (y : Y) → fiber f y → R y
      v y (x , p) = r y (subst Z p (g x))
      Centre : Y → Type₀
      Centre y = Σ[ c ∈ R y ] ((u : fiber f y) → c ≡ v y u)

      unique : (y : Y) → isProp (Centre y)
      unique y = isOfHLevelRetract 1
        (λ { (c , e) → (λ (_ : Unit) → c) , funExt e })
        (λ { (t , p) → t tt , funExt⁻ p }) (λ _ → refl)
        (isOfHLevelPrecomposeConnected 1 n (λ _ → R y , Tr.isOfHLevelTrunc (suc n))
          (λ (_ : fiber f y) → tt) (isConnected→isConnectedFun n (conn y)) (v y))

      initial : Centre y₀
      initial = r y₀ z , Iso.inv (elim.isIsoPrecompose a n (λ u →
        (r y₀ z ≡ v y₀ u) , isOfHLevelPath' n (Tr.isOfHLevelTrunc (suc n)) _ _) cover)
        (λ s → cong (r y₀) (sym (fromPathP (base s))))

      centre : (y : Y) → Centre y
      centre = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → y₀) 1
        (λ y → Centre y , unique y) (isConnectedPoint 1 path y₀)) (λ _ → initial)

      Q : Y → Type₀
      Q y = fiber (r y) (fst (centre y))

      connected : (y : Y) → isConnected (suc n) (Q y)
      connected y = elim.isConnectedPrecompose (r y) (suc n)
        (λ P → (λ s → Tr.elim (λ w → snd (P w)) s) , λ _ → refl) (fst (centre y))

      given : (x : X) → Q (f x)
      given x = g x , sym (snd (centre (f x)) (x , refl) ∙ cong (r (f x)) (transportRefl (g x)))

    Extension = Σ[ h ∈ ((y : Y) → Z y) ] ((x : X) → h (f x) ≡ g x)

    abstract
      extend : {d : ℕ} → (n ≡ suc d) →
        Dimension ℓ-zero d X → Dimension ℓ-zero n Y → T.∥ Extension ∥₁
      extend {d} e dx dy = T.rec T.squash₁ (λ s →
        T.map (λ p → (λ y → fst (s y)) , λ x → cong fst (p x))
          (dx (λ x → s (f x) ≡ given x) (λ x →
            subst (λ k → isConnected k (s (f x) ≡ given x)) e
              (isConnectedPath n (connected (f x)) (s (f x)) (given x)))))
        (dy Q connected)

  Cone = P.cofib (λ s → fst (a s))
  fold : Cone → Y
  fold (P.inl _) = y₀
  fold (P.inr x) = f x
  fold (P.push s i) = snd (a s) (~ i)

  module Split = At (fiber fold) (λ x → P.inr x , refl) (P.inl tt , refl)
    (λ s i → P.push s (~ i) , refl)
