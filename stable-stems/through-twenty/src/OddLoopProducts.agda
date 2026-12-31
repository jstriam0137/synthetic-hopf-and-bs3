{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddLoopProducts where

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

open import Cubical.Data.Nat.Base using (ℕ; suc)
open import StemSeven.LoopProducts using (product)

module At (k : ℕ) where
  private
    inverse : {B : Type₀} {b : B} (x y z : b ≡ b) → x ∙ y ≡ refl → y ∙ z ≡ refl → z ≡ x
    inverse x y z p q = lUnit z ∙ cong (_∙ z) (sym p) ∙ sym (assoc x y z)
      ∙ cong (x ∙_) q ∙ sym (rUnit _)

    n : coHomK-ptd (suc (suc k)) →∙ coHomK-ptd (suc (suc k))
    n = -ₖ_ {n = (suc (suc k))} , refl

    abstract
      negative : (p : typ (Ω (coHomK-ptd (suc (suc k))))) → p ∙ cong (fst n) p ≡ refl
      negative p = ∙≡+₂ k p (cong (fst n) p)
        ∙ null-loop (λ x → x +ₖ fst n x) (0ₖ (suc (suc k))) (rCancelₖ (suc (suc k))) (0ₖ (suc (suc k))) p

  module _ {T : Pointed₀} (f h : coHomK-ptd (suc (suc k)) →∙ Ω T)
    (eq : (x : coHomK (suc (suc k))) → fst h x ≡ fst f x ∙ sym (fst f (fst n x))) where
    private
      g r : coHomK-ptd (suc (suc k)) →∙ Ω T
      g = (λ x → fst f (fst n x)) , snd f
      r = (λ x → sym (fst g x)) , cong sym (snd g)

      abstract
        twice-negative : (p : typ (Ω (coHomK-ptd (suc (suc k))))) → fst (Ω→ r) p ≡ fst (Ω→ f) p
        twice-negative p = inverse (fst (Ω→ f) p) (fst (Ω→ g) p) (fst (Ω→ r) p)
          (sym (Ω→pres∙ f p (cong (fst n) p)) ∙ cong (fst (Ω→ f)) (negative p) ∙ snd (Ω→ f))
          (sym (product g r (const∙ _ _) (λ x → sym (rCancel (fst g x))) p)
            ∙ cong (λ k → fst k p) (Ω→const {A = coHomK-ptd (suc (suc k))} {B = Ω T}))

    abstract
      correction : (p : typ (Ω (coHomK-ptd (suc (suc k))))) →
        fst (Ω→ h) p ≡ fst (Ω→ f) p ∙ fst (Ω→ f) p
      correction p = product f r h eq p ∙ cong (fst (Ω→ f) p ∙_) (twice-negative p)
