{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SectionHeight where

-- Recover the truncation level of a fibre from its section space
-- over a 3-connected base. Each further level costs one loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Connected
import SectionDimension

abstract
  height : (r : ℕ) {B : Type} (b : B) (X : B → Type) (s : (x : B) → X x)
    → isConnected 4 B → isHomogeneous (X b , s b) → (n : ℕ)
    → ((x : B) → isOfHLevel ((4 + r) + n) (X x))
    → isOfHLevel (4 + r) ((x : B) → X x) → (x : B) → isOfHLevel (4 + r) (X x)
  height zero b X s = SectionDimension.At.height b X s
  height (suc r) {B} b X s c h n u t x = T.rec (isProp→isOfHLevelSuc 2 (isPropIsOfHLevel (5 + r)))
    (λ p → subst (λ y → isOfHLevel (5 + r) (X y)) p first)
    (fst (isConnectedPath 3 c b x))
    where
    all : isOfHLevel (4 + r) ((x : B) → s x ≡ s x)
    all = isOfHLevelRetractFromIso (4 + r) (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)) (t s s)
    centre : isOfHLevel (4 + r) (s b ≡ s b)
    centre = height r b (λ x → s x ≡ s x) (λ _ → refl) c
      (isHomogeneousPath _ _) n (λ x → u x _ _) all b
    first : isOfHLevel (5 + r) (X b)
    first = isOfHLevelΩ→isOfHLevel (3 + r) λ y → subst (λ Y → isOfHLevel (4 + r) (typ (Ω Y))) (h y) centre
