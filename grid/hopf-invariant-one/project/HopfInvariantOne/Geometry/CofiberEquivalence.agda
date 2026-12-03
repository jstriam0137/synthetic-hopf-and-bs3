{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CofiberEquivalence where

-- The actual specified-square cofiber map is an equivalence whenever
-- its two vertex maps are equivalences. The proof uses pushout pasting.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
import HopfInvariantOne.Geometry.CofiberCounit as C

module Construction {ℓ : Level} {A B A' B' : Type ℓ}
  (f : A → B) (g : A' → B') (a : A ≃ A') (b : B ≃ B')
  (square : (x : A) → b .fst (f x) ≡ g (a .fst x)) where

  comparisonIso : Iso (cofib f) (cofib g)
  comparisonIso = pushoutIso (λ _ → tt) f (λ _ → tt) g
    a (idEquiv Unit) b refl (funExt square)

  map-agrees : Iso.fun comparisonIso ≡ C.cofiber-map f g (a .fst) (b .fst) square
  map-agrees = funExt λ
    { (inl tt) → refl
    ; (inr x) → refl
    ; (push x i) → refl
    }

  cofiber-map-isEquiv : isEquiv (C.cofiber-map f g (a .fst) (b .fst) square)
  cofiber-map-isEquiv = subst isEquiv map-agrees (isoToIsEquiv comparisonIso)

  cofiberEquiv : cofib∙ f ≃∙ cofib∙ g
  cofiberEquiv = (C.cofiber-map f g (a .fst) (b .fst) square , cofiber-map-isEquiv) , refl
