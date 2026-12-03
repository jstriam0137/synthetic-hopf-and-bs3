{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.TriangleBoxNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Path using (isProp→isPropPathP; compPathr-cancel; compPath→Square)

module At {ℓ : Level} {X : Type ℓ} {x y z : X} (r : x ≡ z) (e : y ≡ z) where
  private
    p = r ∙ sym e
  chosen : Square p r refl e
  chosen = compPath→Square {p = refl} {q = e} {r = p} {s = r}
    (sym (lUnit r) ∙ sym (compPathr-cancel e r))
  trimmed : Square p r refl e
  trimmed i j = compPath-filler r (sym e) (~ i) j

-- At the reflexive diagram, add one constant face to every Kan
-- composition in both native expressions.  This contracts the two
-- squares simultaneously, keeping their (varying) boundary identical.
module Point {ℓ : Level} {X : Type ℓ} (x : X) where
  module Mark (s : I) where
    p : x ≡ x
    p j = hcomp (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (s = i0) → x }) x
    prefix : (a : I) → x ≡ x
    prefix a j = hcomp (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (a = i0) → x ; (s = i0) → x }) x
    retreat : (a : I) → x ≡ x
    retreat a j = hcomp (λ _ → λ { (j = i0) → x ; (j = i1) → x ; (a = i0) → p j ; (s = i0) → x }) (p j)
    cancel : (a : I) → x ≡ x
    cancel a j = hcomp (λ k → λ { (a = i1) → retreat k j ; (a = i0) → x ; (j = i0) → x ; (j = i1) → x ; (s = i0) → x }) (prefix a j)
    chain : (a : I) → x ≡ x
    chain a j = hcomp (λ k → λ { (a = i0) → p j ; (a = i1) → cancel k j ; (j = i0) → x ; (j = i1) → x ; (s = i0) → x }) (prefix (~ a) j)
    last : (a : I) → p (~ a) ≡ x
    last a j = hcomp (λ k → λ { (j = i0) → p (~ a) ; (j = i1) → x ; (a = i0) → x ; (s = i0) → x }) (p (j ∨ ~ a))
    old : Square p refl refl refl
    old i j = hcomp (λ k → λ { (i = i0) → p (j ∧ k) ; (i = i1) → x ; (j = i0) → prefix (~ k) i ; (j = i1) → last (~ k) i ; (s = i0) → x }) (chain j i)
    new : Square p refl refl refl
    new i = prefix (~ i)
  point : At.chosen (refl {x = x}) refl ≡ At.trimmed refl refl
  point = sym (fromPathP {A = λ s → Square (Mark.p s) refl refl refl} (λ s → Mark.old s))
    ∙ fromPathP {A = λ s → Square (Mark.p s) refl refl refl} (λ s → Mark.new s)

module Normalize {ℓ : Level} {X : Type ℓ} {x y z : X} (r : x ≡ z) (e : y ≡ z) where
  private
    at-refl : (z : X) (r : x ≡ z) → At.chosen r refl ≡ At.trimmed r refl
    at-refl = λ _ → J (λ z r → At.chosen r refl ≡ At.trimmed r refl) (Point.point x)
  normalize : At.chosen r e ≡ At.trimmed r e
  normalize = J (λ y q → At.chosen r (sym q) ≡ At.trimmed r (sym q)) (at-refl z r) (sym e)
