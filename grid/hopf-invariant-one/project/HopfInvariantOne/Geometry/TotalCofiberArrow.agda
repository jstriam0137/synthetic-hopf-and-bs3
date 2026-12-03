{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.TotalCofiberArrow where

-- The explicit arrow square behind the total/iterated cofiber comparison.
-- Its pushout-glue filler uses the original specified square.  This file
-- proves the actual connecting-map equation for its induced cofiber map;
-- identification with the space equivalence of TotalCofiber is separate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module Construction {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where

  P : Type ℓ
  P = Pushout f g

  attachment : P → D
  attachment (inl b) = u b
  attachment (inr c) = v c
  attachment (push a i) = square a i

  collapse : P → cofib g
  collapse (inl b) = inl tt
  collapse (inr c) = inr c
  collapse (push a i) = push a i

  relative : cofib g → cofib u
  relative = Cof.cofiber-map g u f v (λ a → sym (square a))

  -- The edge square is the whole triangle filler, not a statement only
  -- about the two point constructors of the pushout.
  quotient-square : (x : P) → relative (collapse x) ≡ inr (attachment x)
  quotient-square (inl b) = push b
  quotient-square (inr c) = refl
  quotient-square (push a i) j =
    compPath→Square (sym (rUnit (push (f a) ∙ cong inr (square a)))) i j

  comparison : cofib∙ attachment →∙ cofib∙ relative
  comparison = Cof.cofiber-map∙ attachment relative collapse inr
    (λ x → sym (quotient-square x))

  comparison-ambient : (d : D) → comparison .fst (inr d) ≡ inr (inr d)
  comparison-ambient d = refl

  comparison-glue : (x : P)
    → cong (comparison .fst) (push x)
      ≡ push (collapse x) ∙ cong inr (quotient-square x)
  comparison-glue x = refl

  connecting-square : Cof.connecting∙ relative ∘∙ comparison
    ≡ suspFun∙ collapse ∘∙ Cof.connecting∙ attachment
  connecting-square = Cof.connecting-natural∙ attachment relative collapse inr
    (λ x → sym (quotient-square x))

