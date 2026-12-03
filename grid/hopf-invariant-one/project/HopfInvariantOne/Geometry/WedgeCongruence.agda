{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.WedgeCongruence where

-- Simultaneous change of both pointed wedge summands. The actual
-- pushout equivalence retains the two supplied basepoint paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)

module Construction {ℓ : Level} {A A' B B' : Pointed ℓ}
  (e : A ≃∙ A') (f : B ≃∙ B') where

  equivalence : (A ⋁∙ₗ B) ≃∙ (A' ⋁∙ₗ B')
  equivalence = isoToEquiv
    (pushoutIso (λ (_ : Unit) → pt A) (λ (_ : Unit) → pt B)
      (λ (_ : Unit) → pt A') (λ (_ : Unit) → pt B')
      (idEquiv Unit) (e .fst) (f .fst)
      (funExt λ _ → e .snd) (funExt λ _ → f .snd)) , cong inl (e .snd)

  left : (x : typ A) → equivalence .fst .fst (inl x) ≡ inl (e .fst .fst x)
  left x = refl

  right : (x : typ B) → equivalence .fst .fst (inr x) ≡ inr (f .fst .fst x)
  right x = refl

  glue : cong (equivalence .fst .fst) (push tt)
    ≡ cong inl (e .snd) ∙∙ push tt ∙∙ cong inr (sym (f .snd))
  glue = refl
