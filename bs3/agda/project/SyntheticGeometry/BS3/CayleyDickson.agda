{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.CayleyDickson where

-- Native port of the imaginaroid join construction.  The nine constructor
-- clauses retain the complete mixed square, built from the suspension
-- diamond rather than a truncated multiplication or an assumed filler.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as Join
import SyntheticGeometry.BS3.JoinDiamond as Diamond

private
  variable ℓ : Level

record Imaginaroid (A : Type ℓ) : Type ℓ where
  field
    reflect : A → A
    reflect-involutive : (a : A) → reflect (reflect a) ≡ a
  conjugate : S.Susp A → S.Susp A
  conjugate = S.suspFun reflect
  negative : S.Susp A → S.Susp A
  negative x = S.invSusp (conjugate x)
  field
    multiply : S.Susp A → S.Susp A → S.Susp A
    unit-left : (x : S.Susp A) → multiply S.north x ≡ x
    unit-right : (x : S.Susp A) → multiply x S.north ≡ x
    factor-negative : (x y : S.Susp A) → multiply x (negative y) ≡ negative (multiply x y)
    conjugate-inverse : (x : S.Susp A) → multiply (conjugate x) x ≡ S.north
    conjugate-product : (x y : S.Susp A)
      → conjugate (multiply x y) ≡ multiply (conjugate y) (conjugate x)

module Double (A : Type ℓ) (structure : Imaginaroid A)
  (associate : (x y z : S.Susp A)
    → Imaginaroid.multiply structure (Imaginaroid.multiply structure x y) z
      ≡ Imaginaroid.multiply structure x (Imaginaroid.multiply structure y z)) where
  open Imaginaroid structure renaming (multiply to base-multiply; unit-left to left-unit; unit-right to right-unit)
  infixl 20 _*_
  X = S.Susp A
  _*_ : X → X → X
  _*_ = base-multiply
  Space = Join.join X X

  conjugate-involutive : (x : X) → conjugate (conjugate x) ≡ x
  conjugate-involutive S.north = refl
  conjugate-involutive S.south = refl
  conjugate-involutive (S.merid a i) j = S.merid (reflect-involutive a j) i
  commute : (x : X) → conjugate (negative x) ≡ negative (conjugate x)
  commute S.north = refl
  commute S.south = refl
  commute (S.merid a i) = refl

  negative-left : (x y : X) → negative x * y ≡ negative (x * y)
  negative-left x y = isoFunInjective
    (iso conjugate conjugate conjugate-involutive conjugate-involutive) _ _
    (conjugate-product (negative x) y
      ∙ cong (conjugate y *_) (commute x)
      ∙ factor-negative (conjugate y) (conjugate x)
      ∙ cong negative (sym (conjugate-product x y)) ∙ sym (commute (x * y)))

  inverse-right : (x : X) → x * conjugate x ≡ S.north
  inverse-right x = cong (_* conjugate x) (sym (conjugate-involutive x))
    ∙ conjugate-inverse (conjugate x)

  module Mixed (a b c d : X) where
    s : X
    s = ((conjugate c * conjugate a) * d) * conjugate b
    f : X → X
    f x = a * (c * negative x)
    g : X → X
    g y = c * (y * b)
    first : f S.south ≡ a * c
    first = cong (a *_) (right-unit c)
    third : g S.north ≡ c * b
    third = cong (c *_) (left-unit b)

    cancellation : a * (c * s) ≡ d * conjugate b
    cancellation = sym (associate a c s)
      ∙ sym (associate (a * c) ((conjugate c * conjugate a) * d) (conjugate b))
      ∙ cong (_* conjugate b) (sym (associate (a * c) (conjugate c * conjugate a) d))
      ∙ cong (λ t → (t * d) * conjugate b)
        (cong ((a * c) *_) (sym (conjugate-product a c)) ∙ inverse-right (a * c))
      ∙ cong (_* conjugate b) (left-unit d)

    second : f s ≡ negative d * conjugate b
    second = cong (a *_) (factor-negative c s) ∙ factor-negative a (c * s)
      ∙ cong negative cancellation ∙ sym (negative-left d (conjugate b))

    fourth : g s ≡ conjugate a * d
    fourth = cong (c *_)
      (associate ((conjugate c * conjugate a) * d) (conjugate b) b
        ∙ cong (((conjugate c * conjugate a) * d) *_) (conjugate-inverse b)
        ∙ right-unit ((conjugate c * conjugate a) * d))
      ∙ sym (associate c (conjugate c * conjugate a) d)
      ∙ cong (_* d) (sym (associate c (conjugate c) (conjugate a)))
      ∙ cong (λ t → (t * conjugate a) * d) (inverse-right c)
      ∙ cong (_* d) (left-unit (conjugate a))

    diamond : Diamond.Shape.Diamond X X (a * c) (negative d * conjugate b) (c * b) (conjugate a * d)
    diamond = transport
      (λ i → Diamond.Shape.Diamond X X (first i) (second i) (third i) (fourth i))
      (Diamond.Image.diamond f g S.south s S.north s (Diamond.Suspension.diamond A s))

    square : Square (Join.push (a * c) (conjugate a * d))
      (sym (Join.push (negative d * conjugate b) (c * b)))
      (Join.push (a * c) (c * b)) (sym (Join.push (negative d * conjugate b) (conjugate a * d)))
    square = Diamond.Shape.square X X _ _ _ _ diamond

  multiply : Space → Space → Space
  multiply (Join.inl a) (Join.inl c) = Join.inl (a * c)
  multiply (Join.inl a) (Join.inr d) = Join.inr (conjugate a * d)
  multiply (Join.inr b) (Join.inl c) = Join.inr (c * b)
  multiply (Join.inr b) (Join.inr d) = Join.inl (negative d * conjugate b)
  multiply (Join.inl a) (Join.push c d j) = Join.push (a * c) (conjugate a * d) j
  multiply (Join.inr b) (Join.push c d j) = Join.push (negative d * conjugate b) (c * b) (~ j)
  multiply (Join.push a b i) (Join.inl c) = Join.push (a * c) (c * b) i
  multiply (Join.push a b i) (Join.inr d) = Join.push (negative d * conjugate b) (conjugate a * d) (~ i)
  multiply (Join.push a b i) (Join.push c d j) = Mixed.square a b c d i j

  unit-left : (x : Space) → multiply (Join.inl S.north) x ≡ x
  unit-left (Join.inl a) j = Join.inl (left-unit a j)
  unit-left (Join.inr b) j = Join.inr (left-unit b j)
  unit-left (Join.push a b i) j = Join.push (left-unit a j) (left-unit b j) i
  unit-right : (x : Space) → multiply x (Join.inl S.north) ≡ x
  unit-right (Join.inl a) j = Join.inl (right-unit a j)
  unit-right (Join.inr b) j = Join.inr (left-unit b j)
  unit-right (Join.push a b i) j = Join.push (right-unit a j) (left-unit b j) i
