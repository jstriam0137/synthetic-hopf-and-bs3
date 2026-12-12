{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JoinNormal where

-- Normalize a map from a join to a family of loops. The two
-- factors may have different types and different endomorphisms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel; compPath→Square; Square→compPath)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Jn

open import StemSeven.CoefficientSphere using (Constant)

module Norm (U V : Type₀) (o₀ : U) (o₁ : V) (Y : Type₀) (a : Jn.join U V → Y) where
    z = a (Jn.inr o₁)
    p : (x : U) (y : V) → a (Jn.inl x) ≡ a (Jn.inr y)
    p x y i = a (Jn.push x y i)
    L : (x : U) → a (Jn.inl x) ≡ z
    L x = p x o₁
    R' : (y : V) → a (Jn.inr y) ≡ z
    R' y = sym (p o₀ y) ∙ p o₀ o₁
    H : U → V → z ≡ z
    H x y = sym (L x) ∙ p x y ∙ R' y
    left : (y : V) → H o₀ y ≡ refl
    left y = cong (sym (L o₀) ∙_) (compPathl-cancel (p o₀ y) (L o₀)) ∙ lCancel (L o₀)
    right : (x : U) → H x o₁ ≡ refl
    right x = cong (sym (L x) ∙_) (cong (L x ∙_) (lCancel (L o₀)) ∙ sym (rUnit (L x))) ∙ lCancel (L x)
    b : Jn.join U V → Y
    b (Jn.inl x) = z
    b (Jn.inr y) = z
    b (Jn.push x y i) = H x y i
    ab : (w : Jn.join U V) → a w ≡ b w
    ab (Jn.inl x) = L x
    ab (Jn.inr y) = R' y
    ab (Jn.push x y i) = compPath→Square {p = p x y} {q = H x y} {r = L x} {s = R' y}
      (sym (compPathl-cancel (L x) (p x y ∙ R' y))) i

    abstract
      constant : ((x : U) (y : V) → H x y ≡ refl) → Constant a
      constant h = z , λ w → ab w ∙ end w
        where
        end : (w : Jn.join U V) → b w ≡ z
        end (Jn.inl x) = refl
        end (Jn.inr y) = refl
        end (Jn.push x y i) j = h x y j i

      compare : (f : U → U) (g : V → V) →
        ((x : U) (y : V) → H (f x) (g y) ≡ H x y) →
        (w : Jn.join U V) → a (Jn.join→ f g w) ≡ a w
      compare f g h w = ab (Jn.join→ f g w) ∙ bb w ∙ sym (ab w)
        where
        bb : (t : Jn.join U V) → b (Jn.join→ f g t) ≡ b t
        bb (Jn.inl _) = refl
        bb (Jn.inr _) = refl
        bb (Jn.push x y i) j = h x y j i

