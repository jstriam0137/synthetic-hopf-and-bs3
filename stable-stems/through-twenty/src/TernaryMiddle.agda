{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryMiddle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base

-- Double inversion on the join follows from the vanishing of the
-- third cross effect. Both degree nine and degree ten use this test.
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel; compPath→Square; Square→compPath)
import Cubical.HITs.Join as Jn
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; rCancelₖ; rUnitₖ; lUnitₖ; ∙≡+₂; rCancel≡refl)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1; Kn→ΩKn+10ₖ; Kn→ΩKn+1-hom)

module At (n : ℕ) where
  d = suc (suc n)
  K = coHomK-ptd (suc d)
  A = typ (Ω K)
  X = coHomK d
  o = 0ₖ d
  τ : A → A
  τ p = cong (-ₖ_ {n = (suc d)}) p

  abstract
    inverse : {T : Type₀} {t : T} (p q : t ≡ t) → p ∙ q ≡ refl → q ≡ sym p
    inverse p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

    inverted : (p : A) → τ p ≡ sym p
    inverted p = inverse p (τ p) (∙≡+₂ (suc n) p (τ p) ∙ rUnit _
      ∙ cong ((cong₂ _+ₖ_ p (τ p)) ∙_) (sym (rCancel≡refl (suc n)))
      ∙ Square→compPath {p = cong₂ _+ₖ_ p (τ p)} {q = refl} {r = b} {s = b}
         (λ i j → rCancelₖ (suc d) (p i) j)
      ∙ cong (_∙ refl) (rCancel≡refl (suc n)) ∙ sym (rUnit refl))
      where
      b : A
      b = rCancelₖ (suc d) (0ₖ (suc d))

  j = Kn→ΩKn+1 d
  abstract
    reverse : (x : X) → j (-ₖ x) ≡ sym (j x)
    reverse x = inverse (j x) (j (-ₖ x)) (sym (Kn→ΩKn+1-hom d x (-ₖ x))
      ∙ cong j (rCancelₖ d x) ∙ Kn→ΩKn+10ₖ d)

  Vanish : Pointed₀ → Type₀
  Vanish T = (f : X → X → X → typ (Ω T))
    (a : (y z : X) → f o y z ≡ refl)
    (b : (x z : X) → f x o z ≡ refl)
    (u : (x y : X) → f x y o ≡ refl) →
    PT.∥ ((x y z : X) → f x y z ≡ refl) ∥₁

  module Reduced (T : Pointed₀) (vanish : Vanish T) where
    private
      L = typ (Ω T)
      abstract
        odd : (h : X → X → L) → ((z : X) → h o z ≡ refl) → ((x : X) → h x o ≡ refl)
          → PT.∥ ((x z : X) → h (-ₖ x) z ≡ sym (h x z)) ∥₁
        odd h a b = PT.map (λ n x z → inverse (h x z) (h (-ₖ x) z)
             (rUnit _ ∙ cong ((h x z ∙ h (-ₖ x) z) ∙_) (sym (n x (-ₖ x) z))
              ∙ compPathl-cancel (h x z ∙ h (-ₖ x) z) (h (x +ₖ (-ₖ x)) z) ∙ cong (λ t → h t z) (rCancelₖ d x) ∙ a z))
          (vanish mixed
            (λ y z → cong₂ (λ (p q : L) → sym p ∙ q)
              (cong (_∙ h y z) (a z) ∙ sym (lUnit _)) (cong (λ t → h t z) (lUnitₖ d y))
              ∙ lCancel _)
            (λ x z → cong₂ (λ (p q : L) → sym p ∙ q)
              (cong (h x z ∙_) (a z) ∙ sym (rUnit _)) (cong (λ t → h t z) (rUnitₖ d x))
              ∙ lCancel _)
            (λ x y → cong₂ (λ (p q : L) → sym p ∙ q)
              (cong₂ _∙_ (b x) (b y) ∙ sym (rUnit _)) (b (x +ₖ y)) ∙ lCancel _))
          where
          mixed : X → X → X → L
          mixed x y z = sym (h x z ∙ h y z) ∙ h (x +ₖ y) z
    abstract
      even : (h : A → A → L) → ((z : A) → h refl z ≡ refl) → ((x : A) → h x refl ≡ refl)
          → PT.∥ ((x z : A) → h (τ x) (τ z) ≡ h x z) ∥₁
      even h a b = PT.map2 (λ p q x z →
        subst2 (λ u v → h (τ u) (τ v) ≡ h u v) (secEq e x) (secEq e z)
          (cong₂ h (swap (invEq e x)) (swap (invEq e z))
            ∙ p (invEq e x) (-ₖ invEq e z) ∙ cong sym (q (invEq e z) (invEq e x))))
        (odd (λ x z → h (j x) (j z)) a' b') (odd (λ z x → h (j x) (j z)) b' a')
        where
        e : X Cubical.Foundations.Equiv.≃ A
        e = Kn≃ΩKn+1 {n = d}
        a' : (z : X) → h (j o) (j z) ≡ refl
        a' = λ z → cong (λ t → h t (j z)) (Kn→ΩKn+10ₖ d) ∙ a (j z)
        b' : (x : X) → h (j x) (j o) ≡ refl
        b' = λ x → cong (h (j x)) (Kn→ΩKn+10ₖ d) ∙ b (j x)
        swap : (x : X) → τ (j x) ≡ j (-ₖ x)
        swap = λ x → inverted (j x) ∙ sym (reverse x)

  W = Jn.join A A
  flip : W → W
  flip = Jn.join→ τ τ

  private
    module Norm (U : Type₀) (o₀ : U) (f : U → U) (Y : Type₀) (a : Jn.join U U → Y) where
      z = a (Jn.inr o₀)
      p : (x y : U) → a (Jn.inl x) ≡ a (Jn.inr y)
      p x y i = a (Jn.push x y i)
      L : (x : U) → a (Jn.inl x) ≡ z
      L x = p x o₀
      R' : (y : U) → a (Jn.inr y) ≡ z
      R' y = sym (p o₀ y) ∙ p o₀ o₀
      H : U → U → z ≡ z
      H x y = sym (L x) ∙ p x y ∙ R' y
      left : (y : U) → H o₀ y ≡ refl
      left y = cong (sym (L o₀) ∙_) (compPathl-cancel (p o₀ y) (L o₀)) ∙ lCancel (L o₀)
      right : (x : U) → H x o₀ ≡ refl
      right x = cong (sym (L x) ∙_) (cong (L x ∙_) (lCancel (L o₀)) ∙ sym (rUnit (L x))) ∙ lCancel (L x)
      b : Jn.join U U → Y
      b (Jn.inl x) = z
      b (Jn.inr y) = z
      b (Jn.push x y i) = H x y i
      ab : (w : Jn.join U U) → a w ≡ b w
      ab (Jn.inl x) = L x
      ab (Jn.inr y) = R' y
      ab (Jn.push x y i) = compPath→Square {p = p x y} {q = H x y} {r = L x} {s = R' y}
        (sym (compPathl-cancel (L x) (p x y ∙ R' y))) i
      bb : ((x y : U) → H (f x) (f y) ≡ H x y) → (w : Jn.join U U) → b (Jn.join→ f f w) ≡ b w
      bb h (Jn.inl x) = refl
      bb h (Jn.inr y) = refl
      bb h (Jn.push x y i) j = h x y j i
      abstract
        step : ((x y : U) → H (f x) (f y) ≡ H x y) → (w : Jn.join U U) → a (Jn.join→ f f w) ≡ a w
        step h w = ab (Jn.join→ f f w) ∙ bb h w ∙ sym (ab w)

  module JoinEven (Y : Type₀) (test : (z : Y) → PT.∥ Vanish (Y , z) ∥₁) (a : W → Y) where
    open Norm A refl τ Y a
    abstract
      invariant : PT.∥ ((w : W) → a (flip w) ≡ a w) ∥₁
      invariant = PT.rec PT.squash₁ (λ v → PT.map step
        (Reduced.even (Y , z) v H left right)) (test z)
