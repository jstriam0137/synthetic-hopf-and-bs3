{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShearComparison where

-- A binary product and change of coordinates suffice for a naturality
-- argument with coefficients in a group. A shear of T × A carries
-- the inclusion of T to the graph of any map T → A. We can therefore
-- test the comparison on projections and equivalences alone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool.Base using (Bool; true; false)

module Pair (T Z : Pointed₀) where
  family : Bool → Pointed₀
  family false = T
  family true = Z
  P : Pointed₀
  P = ((b : Bool) → typ (family b)) , (λ b → pt (family b))

  pack : {A : Pointed₀} → (A →∙ T) → (A →∙ Z) → A →∙ P
  fst (pack u v) x false = fst u x
  fst (pack u v) x true = fst v x
  snd (pack u v) i false = snd u i
  snd (pack u v) i true = snd v i

  last : {A : Pointed₀} → (A →∙ P) → A →∙ Z
  last u = (λ x → fst u x true) , λ i → snd u i true

module Compare (T W : Pointed₀)
  (R : (A : Pointed₀) → (T →∙ A) → (W →∙ A) → Type)
  (u : W →∙ T) (mark : R T (idfun∙ T) u) where

  private
    move : {A B : Pointed₀} (e : A ≃∙ B) (t : T →∙ A) (w : W →∙ A) →
      R A t w → R B (≃∙map e ∘∙ t) (≃∙map e ∘∙ w)
    move {B = B} = Equiv∙J {B = B} (λ A e → (t : T →∙ A) (w : W →∙ A) →
      R A t w → R B (≃∙map e ∘∙ t) (≃∙map e ∘∙ w))
      (λ t w h → subst2 (R B) (sym (∘∙-idʳ t)) (sym (∘∙-idʳ w)) h)

  module At (Z : Pointed₀) (h : isHomogeneous Z) (op : typ Z → typ Z → typ Z)
    (right : (x : typ Z) → op x (pt Z) ≡ x)
    (left : (a : typ Z) → isEquiv (op a))
    (right-action : (a : typ Z) → isEquiv (λ x → op x a)) where
    open Pair T Z
    z = pt Z
    private
      module For (f : T →∙ Z) where
        shear : typ P → typ P
        shear v false = v false
        shear v true = op (fst f (v false)) (v true)

        row : typ P → typ Z ≃ typ Z
        row v = _ , left (fst f (v false))

        back : typ P → typ P
        back v false = v false
        back v true = invEq (row v) (v true)

        e : P ≃∙ P
        fst e = shear , isoToIsEquiv (iso shear back
          (λ v → funExt λ { false → refl ; true → secEq (row v) (v true) })
          (λ v → funExt λ { false → refl ; true → retEq (row v) (v true) }))
        snd e = funExt λ { false → refl ; true → right _ ∙ snd f }

      module Add (w : W →∙ Z) where
        line : typ W → typ Z ≃ typ Z
        line x = _ , right-action (fst w x)
        plus : (W →∙ Z) → W →∙ Z
        plus v = (λ x → fst (line x) (fst v x)) , cong₂ op (snd v) (snd w) ∙ right z
        minus : (W →∙ Z) → W →∙ Z
        minus v = (λ x → invEq (line x) (fst v x)) ,
          cong (invEq (line (pt W))) (snd v ∙ sym (cong (op z) (snd w) ∙ right z))
          ∙ retEq (line (pt W)) z
        adds : isEquiv plus
        adds = isoToIsEquiv (iso plus minus
          (λ v → →∙Homogeneous≡ h (funExt λ x → secEq (line x) _))
          (λ v → →∙Homogeneous≡ h (funExt λ x → retEq (line x) _)))

    abstract
      theorem : (w : W →∙ Z) →
        R P (pack (idfun∙ T) (const∙ _ _)) (pack u w) →
        ((t : T →∙ P) (v : W →∙ P) → R P t v → R Z (last t) (last v)) →
        (e : (T →∙ Z) ≃ (W →∙ Z)) →
        ((f : T →∙ Z) (v : W →∙ Z) → R Z f v → fst e f ≡ v) →
        isEquiv (λ (f : T →∙ Z) → f ∘∙ u)
      theorem w d read e detects = lCancelIsEquiv (Add.plus w) _
        (subst isEquiv (funExt square) (snd e)) (Add.adds w)
        where
        square : (f : T →∙ Z) → fst e f ≡ Add.plus w (f ∘∙ u)
        square f = detects f _ (subst2 (R Z) (→∙Homogeneous≡ h (funExt λ x → right (fst f x)))
          (→∙Homogeneous≡ h refl) (read _ _ (move (For.e f) _ _ d)))
