{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.JoinPanels where

-- Sections over a join are glued from its actual closed cones.  The
-- entire specified left boundary is retained, including its path data.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as J

private variable ℓA ℓB ℓP : Level

module Cones {A : Type ℓA} {B : Type ℓB}
  (P : J.join A B → Type ℓP) (left : (a : A) → P (J.inl a)) where

  include : B → J.join A Unit → J.join A B
  include b = J.join→ (λ a → a) (λ _ → b)

  Panel : B → Type (ℓ-max ℓA ℓP)
  Panel b = Σ ((x : J.join A Unit) → P (include b x))
    (λ f → (a : A) → f (J.inl a) ≡ left a)

  Relative : Type (ℓ-max (ℓ-max ℓA ℓB) ℓP)
  Relative = Σ ((x : J.join A B) → P x)
    (λ f → (a : A) → f (J.inl a) ≡ left a)

  restrict : Relative → (b : B) → Panel b
  restrict f b = (λ x → f .fst (include b x)) , f .snd

  sew : ((b : B) → Panel b) → Relative
  sew d .fst (J.inl a) = left a
  sew d .fst (J.inr b) = d b .fst (J.inr tt)
  sew d .fst (J.push a b i) = hcomp
    (λ j → λ { (i = i0) → d b .snd a j
              ; (i = i1) → d b .fst (J.inr tt) })
    (d b .fst (J.push a tt i))
  sew d .snd a = refl

  restrict-sew : (d : (b : B) → Panel b) (b : B) → restrict (sew d) b ≡ d b
  restrict-sew d b h .fst (J.inl a) = d b .snd a (~ h)
  restrict-sew d b h .fst (J.inr tt) = d b .fst (J.inr tt)
  restrict-sew d b h .fst (J.push a tt i) = hfill
    (λ j → λ { (i = i0) → d b .snd a j
              ; (i = i1) → d b .fst (J.inr tt) })
    (inS (d b .fst (J.push a tt i))) (~ h)
  restrict-sew d b h .snd a j = d b .snd a (~ h ∨ j)

  sew-restrict : (v : Relative) → sew (restrict v) ≡ v
  sew-restrict v h .fst (J.inl a) = v .snd a (~ h)
  sew-restrict v h .fst (J.inr b) = v .fst (J.inr b)
  sew-restrict v h .fst (J.push a b i) = hfill
    (λ j → λ { (i = i0) → v .snd a j
              ; (i = i1) → v .fst (J.inr b) })
    (inS (v .fst (J.push a b i))) (~ h)
  sew-restrict v h .snd a j = v .snd a (~ h ∨ j)

  compare : (v w : Relative) → ((b : B) → restrict v b ≡ restrict w b) → v ≡ w
  compare v w e = sym (sew-restrict v) ∙ cong sew (funExt e) ∙ sew-restrict w
