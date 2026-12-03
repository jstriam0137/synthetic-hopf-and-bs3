{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredBlockDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (degree)
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks

module At (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_)
  open Blocks.At V twice

  private
    erase-degree : ∀ {m k} (f g : C m k) (x : Cell m (suc k))
      → (∀ t → degree t ≡ degree x → f t ≡ g t)
      → erase f x ≡ erase g x
    erase-degree f g (skip x) agree = erase-degree (λ t → f (skip t)) (λ t → g (skip t)) x
      (λ t → agree (skip t))
    erase-degree f g (end x) agree = agree (skip x) refl
    erase-degree f g (more x) agree = refl

    extend-degree : ∀ {m k} (f g : C m k) x → (∀ t → degree t ≡ degree x → f t ≡ g t)
      → extend f x ≡ extend g x
    extend-degree f g (skip x) agree = erase-degree f g x agree
    extend-degree f g (end x) agree = agree x refl
    extend-degree f g (more x) agree = refl

  -- δ only reads values one degree lower. In degree zero the condition
  -- is vacuous, so δ is independent of the cochain and is zero.
  δ-degree : ∀ {m k} (f g : C m k) x
    → (∀ t → suc (degree t) ≡ degree x → f t ≡ g t)
    → δ f x ≡ δ g x
  δ-degree f g no-colors agree = refl
  δ-degree f g (skip x) agree = δ-degree (λ t → f (skip t)) (λ t → g (skip t)) x (λ t → agree (skip t))
  δ-degree f g (end x) agree = δ-degree (λ t → f (end t)) (λ t → g (end t)) x (λ t → agree (end t))
  δ-degree f g (more x) agree = cong₂ _+_ (agree (skip x) refl)
    (cong₂ _+_ (δ-degree (λ t → f (more t)) (λ t → g (more t)) x (λ t p → agree (more t) (cong suc p)))
      (erase-degree (λ t → f (end t)) (λ t → g (end t)) x (λ t p → agree (end t) (cong suc p))))

  -- H only reads one degree higher. Thus the explicit primitive of
  -- a homogeneous cocycle is supported in the previous degree.
  H-degree : ∀ {m k} (f g : C m k) x
    → (∀ t → degree t ≡ suc (degree x) → f t ≡ g t)
    → H f x ≡ H g x
  H-degree {k = zero} f g x agree = refl
  H-degree {zero} {suc k} f g () agree
  H-degree {suc m} {suc k} f g x agree = cong₂ _+_ (first x agree)
    (extend-degree (H (sample f)) (H (sample g)) x
      (λ t p → H-degree (sample f) (sample g) t
        (λ v h → agree (end v) (h ∙ cong suc p))))
    where
    first : (w : Cell (suc m) (suc k))
      → (∀ t → degree t ≡ suc (degree w) → f t ≡ g t)
      → firstH f w ≡ firstH g w
    first (skip x) a = a (more x) refl
    first (end x) a = refl
    first (more x) a = refl
