{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.SteenrodSource.Cubical.HITs.Pushout where

open import HopfInvariantOne.SteenrodSource.Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout public

-- relational pushout
module _ {ℓ ℓ' ℓ'' : Level} (A : Type ℓ) (B : Type ℓ') (R : A → B → Type ℓ'') where
  data PushoutR : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ'')) where
    inlR : A → PushoutR
    inrR : B → PushoutR
    pushR : (a : A) (b : B) → R a b → inlR a ≡ inrR b

  PushoutR' : Type _
  PushoutR' = Pushout {A = Σ[ a ∈ A ] Σ[ b ∈ B ] R a b} fst (fst ∘ snd)

  PushoutR→Pushout : PushoutR → PushoutR'
  PushoutR→Pushout (inlR x) = inl x
  PushoutR→Pushout (inrR x) = inr x
  PushoutR→Pushout (pushR a b x i) = push (a , b , x) i

  Pushout→PushoutR : PushoutR' → PushoutR
  Pushout→PushoutR (inl x) = inlR x
  Pushout→PushoutR (inr x) = inrR x
  Pushout→PushoutR (push (a , b , x) i) = pushR a b x i

  Iso-PushoutR-Pushout : Iso PushoutR PushoutR'
  Iso.fun Iso-PushoutR-Pushout = PushoutR→Pushout
  Iso.inv Iso-PushoutR-Pushout = Pushout→PushoutR
  Iso.sec Iso-PushoutR-Pushout (inl x) = refl
  Iso.sec Iso-PushoutR-Pushout (inr x) = refl
  Iso.sec Iso-PushoutR-Pushout (push a i) = refl
  Iso.ret Iso-PushoutR-Pushout (inlR x) = refl
  Iso.ret Iso-PushoutR-Pushout (inrR x) = refl
  Iso.ret Iso-PushoutR-Pushout (pushR a b x i) = refl

