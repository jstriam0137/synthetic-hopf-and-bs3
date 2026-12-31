{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BasedLoopHomotopy where

-- Correct a free homotopy between maps to a loop space at the
-- distinguished point. The correction only uses paths in the target.
-- In particular projection from a dependent sum preserves it strictly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)

module Into (Y : Pointed₀) where
  private
    y = pt Y
    L = typ (Ω Y)

    shift : (p : L) (q : p ≡ refl) → p ∙ sym p ≡ p
    shift p q = cong (p ∙_) (cong sym q) ∙ sym (rUnit p)

    D : (z : typ Y) → y ≡ z → Type
    D z p = p ∙ sym p ≡ refl

    close : (p : L) → p ∙ sym p ≡ refl
    close p = J D (shift refl refl) p

    unit-square : (p : L) (q : refl ≡ p) →
      PathP (λ i → shift p (sym q) i ≡ refl) (close p) (sym q)
    unit-square p q = J (λ u v → PathP (λ i → shift u (sym v) i ≡ refl) (close u) (sym v))
      (subst (λ z → PathP (λ i → shift refl refl i ≡ refl) z refl)
        (sym (JRefl D (shift refl refl))) (λ i j → shift refl refl (i ∨ j))) q

    norm : {X : Pointed₀} → (typ X → L) → X →∙ Ω Y
    norm {X} f = (λ x → f x ∙ sym (f (pt X))) , close (f (pt X))

    normalize : {X : Pointed₀} (f : X →∙ Ω Y) → norm {X} (fst f) ≡ f
    normalize {X} (f , p) = ΣPathP
      (funExt (λ x → cong (f x ∙_) (cong sym p) ∙ sym (rUnit (f x))) , unit-square (f (pt X)) (sym p))

  based : {X : Pointed₀} (f g : X →∙ Ω Y) → fst f ≡ fst g → f ≡ g
  based {X} f g h = sym (normalize f) ∙∙ cong (norm {X}) h ∙∙ normalize g

  compose : {X K : Pointed₀} (f : K →∙ Y) (g : X →∙ K) →
    Ω→ (f ∘∙ g) ≡ Ω→ f ∘∙ Ω→ g
  compose f g = based _ _ (funExt (Ω→∘ f g))
