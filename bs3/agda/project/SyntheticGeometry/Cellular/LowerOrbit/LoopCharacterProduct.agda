{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.LoopCharacterProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πFun)
import Cubical.HITs.SetTruncation as ST
import SyntheticGeometry.Cellular.CirclePairing as CP

private
  variable
    ℓX ℓZ : Level

boundary : {Z : Pointed ℓZ} {a b : typ (Ω Z)}
  → a ≡ refl → b ≡ refl → a ∙ b ≡ refl
boundary pa pb = cong₂ _∙_ pa pb ∙ sym (rUnit refl)

-- The complete unit filler matters: refl∙refl is not replaced by refl
-- definitionally. CirclePairing supplies the required interchange cube.
corrected : {Z : Pointed ℓZ} (a b : typ (Ω Z))
  (pa : a ≡ refl) (pb : b ≡ refl) (p : a ≡ a) (q : b ≡ b)
  → sym (boundary pa pb) ∙∙ cong₂ _∙_ p q ∙∙ boundary pa pb
    ≡ (sym pa ∙∙ p ∙∙ pa) ∙ (sym pb ∙∙ q ∙∙ pb)
corrected {ℓZ = ℓZ} {Z = Z} a b pa pb = main a (sym pa) b (sym pb)
  where
  statement : (a : typ (Ω Z)) → refl ≡ a
    → (b : typ (Ω Z)) → refl ≡ b → Type ℓZ
  statement a pa b pb = (p : a ≡ a) (q : b ≡ b)
    → sym (boundary (sym pa) (sym pb)) ∙∙ cong₂ _∙_ p q ∙∙ boundary (sym pa) (sym pb)
      ≡ (pa ∙∙ p ∙∙ sym pa) ∙ (pb ∙∙ q ∙∙ sym pb)
  at-base : statement refl refl refl refl
  at-base p q =
    cong (λ r → sym r ∙∙ cong₂ _∙_ p q ∙∙ r)
      (sym (lUnit (sym (rUnit refl))))
    ∙ transport (PathP≡doubleCompPathˡ (sym (rUnit refl))
        (cong₂ _∙_ p q) (p ∙ q) (sym (rUnit refl)))
        (λ j i → CP.sum-square p q i (~ j))
    ∙ cong₂ _∙_ (rUnit p) (rUnit q)
  main : (a : typ (Ω Z)) (pa : refl ≡ a)
    (b : typ (Ω Z)) (pb : refl ≡ b) → statement a pa b pb
  main a pa = J (λ a pa → (b : typ (Ω Z)) (pb : refl ≡ b) → statement a pa b pb)
    (λ b pb → J (statement refl refl) at-base pb) pa

pair : {X : Pointed ℓX} {Z : Pointed ℓZ}
  → (X →∙ Ω Z) → (X →∙ Ω Z) → X →∙ Ω Z
pair f g = (λ x → fst f x ∙ fst g x) , boundary (snd f) (snd g)

on-loops : {X : Pointed ℓX} {Z : Pointed ℓZ}
  (f g : X →∙ Ω Z) (p : typ (Ω X))
  → fst (Ω→ (pair f g)) p ≡ fst (Ω→ f) p ∙ fst (Ω→ g) p
on-loops {X = X} f g p = corrected (fst f (pt X)) (fst g (pt X))
  (snd f) (snd g) (cong (fst f) p) (cong (fst g) p)

on-pi : {X : Pointed ℓX} {Z : Pointed ℓZ}
  (f g : X →∙ Ω Z) (x : fst (πGr 0 X))
  → πFun 0 (pair f g) x
    ≡ GroupStr._·_ (snd (πGr 0 (Ω Z))) (πFun 0 f x) (πFun 0 g x)
on-pi f g = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ p → cong ST.∣_∣₂ (on-loops f g p))
