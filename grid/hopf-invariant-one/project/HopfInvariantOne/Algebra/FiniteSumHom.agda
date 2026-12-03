{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteSumHom where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
import HopfInvariantOne.Algebra.PrimaryAdem as Primary

-- Actual finite sums of additive maps, with the exact evaluation equation
-- for the finite-sum convention used by the primary Adem action.
module Construction {ℓ ℓ'} (G : AbGroup ℓ) (H : AbGroup ℓ') where
  module P = Primary.Additive H
  open AbGroupStr (H .snd) renaming (_+_ to _+H_)

  scaleHom : Bool → AbGroupHom G H → AbGroupHom G H
  scaleHom false f = trivGroupHom
  scaleHom true f = f

  scale-evaluation : (b : Bool) (f : AbGroupHom G H) (x : G .fst)
    → scaleHom b f .fst x ≡ P.scale b (f .fst x)
  scale-evaluation false f x = refl
  scale-evaluation true f x = refl

  sumHom : ℕ → (ℕ → AbGroupHom G H) → AbGroupHom G H
  sumHom zero f = trivGroupHom
  sumHom (suc n) f = addGroupHom G H (f n) (sumHom n f)

  sum-evaluation : (n : ℕ) (f : ℕ → AbGroupHom G H) (x : G .fst)
    → sumHom n f .fst x ≡ P.sumBelow n (λ j → f j .fst x)
  sum-evaluation zero f x = refl
  sum-evaluation (suc n) f x = cong (f n .fst x +H_) (sum-evaluation n f x)

  weighted : ℕ → (ℕ → Bool) → (ℕ → AbGroupHom G H) → AbGroupHom G H
  weighted n weights f = sumHom n (λ j → scaleHom (weights j) (f j))

  weighted-evaluation : (n : ℕ) (weights : ℕ → Bool) (f : ℕ → AbGroupHom G H) (x : G .fst)
    → weighted n weights f .fst x ≡ P.sumBelow n (λ j → P.scale (weights j) (f j .fst x))
  weighted-evaluation zero weights f x = refl
  weighted-evaluation (suc n) weights f x = cong₂ _+H_
    (scale-evaluation (weights n) (f n) x) (weighted-evaluation n weights f x)
