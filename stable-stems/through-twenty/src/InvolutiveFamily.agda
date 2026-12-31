{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InvolutiveFamily where

-- A loop of maps of order two extends across the Moore space of
-- the circle. If a composite contracts over the circle, its square
-- contracts on that Moore space by using the other factor on the cone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)

circle : {X : Type₀} {x : X} → x ≡ x → S¹ → X
circle {x = x} p base = x
circle p (loop i) = p i

double : S¹ → S¹
double = circle (loop ∙ loop)
M = cofib double
inc : S¹ → M
inc = inr
b : M
b = inr base
line : b ≡ b
line = cong inc loop

abstract
  contract : {Z : Type₀} (z : Z) (f : S¹ → Z) → f base ≡ z →
    cong f loop ≡ refl → (a : S¹) → f a ≡ z
  contract z f q p a = step a ∙ q
    where
    step : (a : S¹) → f a ≡ f base
    step base = refl
    step (loop i) j = p j i

  forget : {X Z : Type₀} (f g : X → Z) (h : (x : X) → f x ≡ g x)
    {x : X} (p : x ≡ x) → cong f p ≡ refl → cong g p ≡ refl
  forget f g h {x} p e = subst (λ u → cong u p ≡ refl) (funExt h) e

  period : line ∙ line ≡ refl
  period = sym (cong-∙ inc loop loop) ∙ forget (λ _ → inl tt)
    (λ a → inc (double a)) (λ a → push a) loop refl

module Family {X : Type₀} {x : X} (p : x ≡ x) (q : p ∙ p ≡ refl) where
  private
    s : (a : S¹) → x ≡ circle p (double a)
    s a = sym (contract x (λ u → circle p (double u)) refl (cong-∙ (circle p) loop loop ∙ q) a)
  run : M → X
  run (inl tt) = x
  run (inr a) = circle p a
  run (push a i) = s a i

  module Pair {Y Z : Pointed₀} (f : X → Y →∙ Z) (u : X → typ Y)
    (a : u x ≡ pt Y) (h : f x ≡ const∙ Y Z) (dies : cong f p ≡ refl) where
    private
      c : (z : S¹) → f (circle p z) ≡ const∙ Y Z
      c = contract _ (λ z → f (circle p z)) h dies
      right : (v : Y →∙ Z) → fst v (u x) ≡ pt Z
      right v = cong (fst v) a ∙ snd v
      left : (y : X) → f y ≡ const∙ Y Z → fst (f y) (u y) ≡ pt Z
      left y t = cong (λ v → fst v (u y)) t

      abstract
        corner : (v : Y →∙ Z) (t : v ≡ const∙ Y Z) →
          right v ≡ cong (λ g → fst g (u x)) t
        corner v t = J (λ w e → right w ≡ cong (λ g → fst g (u x)) (sym e))
          (sym (rUnit refl)) (sym t)

        glue : {y : X} (d : x ≡ y) (t : f y ≡ const∙ Y Z) →
          PathP (λ i → fst (f (d i)) (u (d i)) ≡ pt Z) (right (f x)) (left y t)
        glue d = J (λ y e → (t : f y ≡ const∙ Y Z) →
          PathP (λ i → fst (f (e i)) (u (e i)) ≡ pt Z) (right (f x)) (left y t))
          (corner (f x)) d

    null : (z : M) → fst (f (run z)) (u (run z)) ≡ pt Z
    null (inl tt) = right (f x)
    null (inr z) = left _ (c z)
    null (push z i) = glue (s z) (c (double z)) i
