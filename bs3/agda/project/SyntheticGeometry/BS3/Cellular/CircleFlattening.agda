{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.CircleFlattening where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base

-- The circle case of the native Cubical pushout flattening proof.  The
-- explicit glue/unglue cubes below are the corresponding one-vertex formulas
-- from Cubical.HITs.Pushout.Flattening; the total projection keeps its loop.
module Flattening {ℓ : Level} (A : Type ℓ) (e : A ≃ A) where
  data Torus : Type ℓ where
    point : A → Torus
    turn : (a : A) → point a ≡ point (fst e a)

  Cover : S¹ → Type ℓ
  Cover base = A
  Cover (loop i) = ua e i
  Total : Type ℓ
  Total = Σ S¹ Cover

  forward : Torus → Total
  forward (point a) = base , a
  forward (turn a i) = loop i , ua-gluePt e i a
  backward : Total → Torus
  backward (base , a) = point a
  backward (loop i , a) = hcomp (λ j → λ
    { (i = i0) → turn a (~ j)
    ; (i = i1) → point a }) (point (ua-unglue e i a))

  backward-forward : (z : Torus) → backward (forward z) ≡ z
  backward-forward (point a) = refl
  backward-forward (turn a i) j = hcomp (λ k → λ
    { (i = i0) → turn (ua-gluePt e i0 a) (~ k)
    ; (i = i1) → point (ua-gluePt e i1 a)
    ; (j = i1) → turn a (i ∨ ~ k) })
    (point (ua-unglue e i (ua-gluePt e i a)))

  glue-square : SquareP (λ i k → ua e i → ua e (i ∨ ~ k))
    (λ k a → ua-gluePt e (~ k) a) (λ k a → a)
    (λ i a → ua-unglue e i a) (λ i a → a)
  glue-square i k a = ua-glue e (i ∨ ~ k) (λ { ((i ∨ ~ k) = i0) → a })
    (inS (ua-unglue e i a))

  forward-backward : (z : Total) → forward (backward z) ≡ z
  forward-backward (base , a) = refl
  forward-backward (loop i , a) j = comp (λ _ → Total)
    (λ k → λ
      { (i = i0) → loop (~ k) , ua-gluePt e (~ k) a
      ; (i = i1) → base , a
      ; (j = i1) → loop (i ∨ ~ k) , glue-square i k a })
    (base , ua-unglue e i a)

  equivalence : Torus ≃ Total
  equivalence = isoToEquiv (iso forward backward forward-backward backward-forward)
