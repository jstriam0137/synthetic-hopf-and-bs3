{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopTranspose where

-- Normalize a square to carry transposition to reflection. The
-- equality is strict because the two diagonal contractions enter
-- symmetrically in the cubical filler.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Homotopy.Loopspace using (Ω)

module At (X : Pointed₀) where
  D = typ (Ω (Ω X))
  flip : D → D
  flip a i j = a j i

  normalize : D → D
  normalize a i j = hcomp (λ k → λ
    { (i = i0) → a (j ∧ ~ k) j
    ; (i = i1) → a j (j ∧ ~ k)
    ; (j = i0) → pt X
    ; (j = i1) → pt X }) (a j j)

  reflects : (a : D) → normalize (flip a) ≡ sym (normalize a)
  reflects a = refl

  abstract
    unchanged : (a : D) → normalize a ≡ a
    unchanged a = move ∙ sym constant
      where
      punch : D
      punch i j = hcomp (λ k → λ
        { (i = i0) → pt X ; (i = i1) → pt X
        ; (j = i0) → pt X ; (j = i1) → pt X }) (a i j)
      constant : a ≡ punch
      constant s i j = hfill (λ k → λ
        { (i = i0) → pt X ; (i = i1) → pt X
        ; (j = i0) → pt X ; (j = i1) → pt X }) (inS (a i j)) s
      move : normalize a ≡ punch
      move s i j = hcomp (λ k → λ
        { (i = i0) → a (j ∧ ~ s ∧ ~ k) j
        ; (i = i1) → a (s ∨ j) (j ∧ ~ k)
        ; (j = i0) → pt X
        ; (j = i1) → pt X }) (a ((i ∧ s) ∨ (i ∧ j) ∨ (~ s ∧ j)) j)
