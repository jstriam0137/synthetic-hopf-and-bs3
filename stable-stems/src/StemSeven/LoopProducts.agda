{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LoopProducts where

-- Loop a pointwise product, even when none of the three maps
-- comes with a strictly computing basepoint equality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; rUnit; rCancel; cong₂Funct)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; Ω→const)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import StemSeven.LoopCoefficient using (null-loop)

module _ {A T : Pointed₀} where
  abstract
    product : (f g h : A →∙ Ω T) → ((x : typ A) → fst h x ≡ fst f x ∙ fst g x) →
      (p : typ (Ω A)) → fst (Ω→ h) p ≡ fst (Ω→ f) p ∙ fst (Ω→ g) p
    product f g h eq p =
      cong (λ k → fst (Ω→ k) p) h-path
      ∙ cong (fst (Ω→ adjust)) (cong₂Funct _∙_ (cong (fst f) p) (cong (fst g) p))
      ∙ Ω→pres∙ adjust (cong (fst l) p) (cong (fst r) p)
      ∙ cong₂ _∙_ (cong (λ k → fst (Ω→ k) p) l-path) (cong (λ k → fst (Ω→ k) p) r-path)
      where
      o : typ A
      o = pt A
      e : fst f o ∙ fst g o ≡ refl
      e = sym (eq o) ∙ snd h
      adjust : (typ (Ω T) , (fst f o ∙ fst g o)) →∙ Ω T
      adjust = (λ x → x) , e
      l r m : A →∙ Ω T
      l = (λ x → fst f x ∙ fst g o) , e
      r = (λ x → fst f o ∙ fst g x) , e
      m = (λ x → fst f x ∙ fst g x) , e
      h-path : h ≡ m
      h-path = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt eq)
      l-path : l ≡ f
      l-path = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        cong (fst f x ∙_) (snd g) ∙ sym (rUnit _))
      r-path : r ≡ g
      r-path = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        cong (_∙ fst g x) (snd f) ∙ sym (lUnit _))

private
  inverse : {B : Type₀} {b : B} (x y z : b ≡ b) → x ∙ y ≡ refl → y ∙ z ≡ refl → z ≡ x
  inverse x y z p q = lUnit z ∙ cong (_∙ z) (sym p) ∙ sym (assoc x y z)
    ∙ cong (x ∙_) q ∙ sym (rUnit _)

  n : coHomK-ptd 4 →∙ coHomK-ptd 4
  n = -ₖ_ {n = 4} , refl

  abstract
    negative : (p : typ (Ω (coHomK-ptd 4))) → p ∙ cong (fst n) p ≡ refl
    negative p = ∙≡+₂ 2 p (cong (fst n) p)
      ∙ null-loop (λ x → x +ₖ fst n x) (0ₖ 4) (rCancelₖ 4) (0ₖ 4) p

module _ {T : Pointed₀} (f h : coHomK-ptd 4 →∙ Ω T)
  (eq : (x : coHomK 4) → fst h x ≡ fst f x ∙ sym (fst f (fst n x))) where
  private
    g r : coHomK-ptd 4 →∙ Ω T
    g = (λ x → fst f (fst n x)) , snd f
    r = (λ x → sym (fst g x)) , cong sym (snd g)

    abstract
      twice-negative : (p : typ (Ω (coHomK-ptd 4))) → fst (Ω→ r) p ≡ fst (Ω→ f) p
      twice-negative p = inverse (fst (Ω→ f) p) (fst (Ω→ g) p) (fst (Ω→ r) p)
        (sym (Ω→pres∙ f p (cong (fst n) p)) ∙ cong (fst (Ω→ f)) (negative p) ∙ snd (Ω→ f))
        (sym (product g r (const∙ _ _) (λ x → sym (rCancel (fst g x))) p)
          ∙ cong (λ k → fst k p) (Ω→const {A = coHomK-ptd 4} {B = Ω T}))

  abstract
    correction : (p : typ (Ω (coHomK-ptd 4))) →
      fst (Ω→ h) p ≡ fst (Ω→ f) p ∙ fst (Ω→ f) p
    correction p = product f r h eq p ∙ cong (fst (Ω→ f) p ∙_) (twice-negative p)
