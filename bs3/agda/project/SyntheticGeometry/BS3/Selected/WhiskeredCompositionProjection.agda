{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.WhiskeredCompositionProjection where

-- Cancel a retained projection correction after a second map. The
-- direct composite-map congFunct is related by its exact composition
-- witness, rather than by a chosen replacement path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor

factor : ∀ {ℓA ℓB ℓC} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
  (f : A → B) (g : B → C) {x y z : A} (p : x ≡ y) (q : y ≡ z)
  {r : f x ≡ f z} (alpha : r ≡ cong f p ∙ cong f q)
  → cong (cong g) (alpha ∙ sym (congFunct f p q)) ∙ congFunct (g ∘ f) p q
    ≡ cong (cong g) alpha ∙ congFunct g (cong f p) (cong f q)
factor f g p q alpha =
  cong (_∙ congFunct (g ∘ f) p q)
    (congFunct (cong g) alpha (sym (congFunct f p q)))
  ∙ cong ((a ∙ sym b) ∙_) (Functor.composition f g p q)
  ∙ sym (assoc a (sym b) (b ∙ c))
  ∙ cong (a ∙_) (compPathl-cancel (sym b) c)
  where
  a = cong (cong g) alpha
  b = cong (cong g) (congFunct f p q)
  c = congFunct g (cong f p) (cong f q)
