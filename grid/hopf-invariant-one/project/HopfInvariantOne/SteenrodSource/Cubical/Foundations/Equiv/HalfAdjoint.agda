{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.Cubical.Foundations.Equiv.HalfAdjoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.HalfAdjoint public

private variable ℓ ℓ' : Level

module _ {ℓ'' ℓ'''} {A : Type ℓ} {A' : Type ℓ'}
  {B : A → Type ℓ''} {B' : A' → Type ℓ'''}
  (e : Iso A A') (f : (x : A) → Iso (B x) (B' (Iso.fun e x))) where
  e' = iso→HAEquiv e

  ΠIso : Iso ((x : A) → B x) ((x : A') → B' x)
  Iso.fun ΠIso g x =
    subst B' (isHAEquiv.rinv (snd e') x) (Iso.fun (f _) (g (Iso.inv e x)))
  Iso.inv ΠIso g x = Iso.inv (f _) (g (Iso.fun e x))
  Iso.sec ΠIso g =
    funExt λ x
    → cong (subst B' (isHAEquiv.rinv (snd e') x))
              (Iso.sec (f (Iso.inv e x)) _)
     ∙ (λ j → transp (λ k → B' (isHAEquiv.rinv (snd e') x (k ∨ j))) j
                 (g (isHAEquiv.rinv (snd e') x j)))
  Iso.ret ΠIso g =
    funExt λ x
     → cong (Iso.inv (f x))
         ((λ j → subst B' (isHAEquiv.com (snd e') x (~ j))
                   (Iso.fun (f (Iso.inv e (Iso.fun e x)))
                     (g (Iso.inv e (Iso.fun e x)))))
        ∙ λ j → transp (λ k → B' (fst e' (isHAEquiv.linv (snd e') x (j ∨ k)))) j
                        (Iso.fun (f (isHAEquiv.linv (snd e') x j))
                          (g (isHAEquiv.linv (snd e') x j))))
     ∙ Iso.ret (f x) (g x)
