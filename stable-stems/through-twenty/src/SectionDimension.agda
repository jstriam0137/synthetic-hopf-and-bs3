{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SectionDimension where

-- Apply the groupoid bound to the loop family. This gives
-- evaluation for a family of 2-types, and a pointwise height
-- bound one connectivity degree earlier.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Equiv using (isEquiv; compEquiv)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as T
import ShortSections

module At {B : Type} (b : B) (X : B → Type) (s : (x : B) → X x) where
  private
    F : B → Pointed₀
    F x = X x , s x
    P = (x : B) → X x
    L = (x : B) → s x ≡ s x

  abstract
    height : isConnected 4 B → isHomogeneous (F b) → (n : ℕ)
      → ((x : B) → isOfHLevel (4 + n) (X x)) → isOfHLevel 4 P → (x : B) → isOfHLevel 4 (X x)
    height c h n u t x = T.rec (isProp→isOfHLevelSuc 2 (isPropIsOfHLevel 4))
      (λ p → subst (λ y → isOfHLevel 4 (X y)) p first)
      (fst (isConnectedPath 3 c b x))
      where
      all : isGroupoid L
      all = isOfHLevelRetractFromIso 3 (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)) (t s s)
      centre : isGroupoid (typ (Ω (F b)))
      centre = ShortSections.Over.At.height c b (λ x → s x ≡ s x) (λ _ → refl)
        (isHomogeneousPath _ _) n (λ x → u x _ _) all b
      first : isOfHLevel 4 (X b)
      first = isOfHLevelΩ→isOfHLevel 2 λ y → subst (λ Y → isGroupoid (typ (Ω Y))) (h y) centre

    evaluate : isConnected 5 B → isHomogeneous (F b) → (n : ℕ)
      → ((x : B) → isOfHLevel (4 + n) (X x)) → isOfHLevel 4 P → isEquiv (λ (t : P) → t b)
    evaluate c h n u t = snd (compEquiv (_ , elim.isEquivPrecompose (λ _ → b) 4
      (λ x → X x , height (isConnectedSubtr 4 1 c) h n u t x) (isConnectedPoint 4 c b))
      (_ , isoToIsEquiv (iso (λ v → v tt) (λ a _ → a) (λ _ → refl) (λ _ → refl))))
