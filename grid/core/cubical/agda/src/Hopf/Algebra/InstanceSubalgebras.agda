{-# OPTIONS --safe --cubical #-}
-- 050 compiler port: exact original operations and statements; the current
-- Cubical reflection macro replaces the removed solveInPlace proof macro.
module Hopf.Algebra.InstanceSubalgebras where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (_∷_; [])
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int
open import Cubical.Tactics.CommRingSolver.Reflection
import Hopf.Algebra.InstanceOctonionCertificates as Original

-- Concrete controls inside the ORIGINAL octonion multiplication table.
-- They share its checked norm theorem. No associativity or topological
-- realization theorem is an input or a conclusion of this module.
module Over {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  module O = Original.Orthogonal8 R

  record Complex2 : Type ℓ where
    constructor complex
    field c0 c1 : fst R
  open Complex2 public

  record Quaternion4 : Type ℓ where
    constructor quaternion
    field q0 q1 q2 q3 : fst R
  open Quaternion4 public

  pad2 : Complex2 → O.Vector8
  pad2 x = O.vec8 (c0 x) (c1 x) 0r 0r 0r 0r 0r 0r

  project2 : O.Vector8 → Complex2
  project2 x = complex (O.v0 x) (O.v1 x)

  project-pad2 : (x : Complex2) → project2 (pad2 x) ≡ x
  project-pad2 x = refl

  pad4 : Quaternion4 → O.Vector8
  pad4 x = O.vec8 (q0 x) (q1 x) (q2 x) (q3 x) 0r 0r 0r 0r

  project4 : O.Vector8 → Quaternion4
  project4 x = quaternion (O.v0 x) (O.v1 x) (O.v2 x) (O.v3 x)

  project-pad4 : (x : Quaternion4) → project4 (pad4 x) ≡ x
  project-pad4 x = refl

  multiply2 : Complex2 → Complex2 → Complex2
  multiply2 (complex x0 x1) (complex y0 y1) =
    complex (x0 · y0 - x1 · y1) (x0 · y1 + x1 · y0)

  multiply4 : Quaternion4 → Quaternion4 → Quaternion4
  multiply4 (quaternion x0 x1 x2 x3) (quaternion y0 y1 y2 y3) =
    quaternion
      (x0 · y0 - x1 · y1 - x2 · y2 - x3 · y3)
      (x0 · y1 + x1 · y0 + x2 · y3 - x3 · y2)
      (x0 · y2 - x1 · y3 + x2 · y0 + x3 · y1)
      (x0 · y3 + x1 · y2 - x2 · y1 + x3 · y0)

  unit2 : Complex2
  unit2 = complex 1r 0r

  unit4 : Quaternion4
  unit4 = quaternion 1r 0r 0r 0r

  norm2 : Complex2 → fst R
  norm2 x = c0 x · c0 x + c1 x · c1 x

  norm4 : Quaternion4 → fst R
  norm4 x = q0 x · q0 x + q1 x · q1 x + q2 x · q2 x + q3 x · q3 x

  pad2-unit : pad2 unit2 ≡ O.unit-vector
  pad2-unit = refl

  pad4-unit : pad4 unit4 ≡ O.unit-vector
  pad4-unit = refl

  -- These coordinate equalities check the original sign convention and
  -- prove that no discarded coordinate is created by either product.
  abstract
    pad2-multiply : (x y : Complex2) →
      O.multiply (pad2 x) (pad2 y) ≡ pad2 (multiply2 x y)
    pad2-multiply (complex x0 x1) (complex y0 y1) = O.vector-path
      {x = O.multiply (pad2 (complex x0 x1)) (pad2 (complex y0 y1))}
      {y = pad2 (multiply2 (complex x0 x1) (complex y0 y1))}
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)

    pad4-multiply : (x y : Quaternion4) →
      O.multiply (pad4 x) (pad4 y) ≡ pad4 (multiply4 x y)
    pad4-multiply (quaternion x0 x1 x2 x3) (quaternion y0 y1 y2 y3) = O.vector-path
      {x = O.multiply (pad4 (quaternion x0 x1 x2 x3)) (pad4 (quaternion y0 y1 y2 y3))}
      {y = pad4 (multiply4 (quaternion x0 x1 x2 x3) (quaternion y0 y1 y2 y3))}
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)
      (solve! R)

    pad2-norm : (x : Complex2) → O.norm (pad2 x) ≡ norm2 x
    pad2-norm (complex x0 x1) = solve! R

    pad4-norm : (x : Quaternion4) → O.norm (pad4 x) ≡ norm4 x
    pad4-norm (quaternion x0 x1 x2 x3) =
      solve! R

  multiply2-unit-left : (x : Complex2) → multiply2 unit2 x ≡ x
  multiply2-unit-left x =
    cong project2 (sym (pad2-multiply unit2 x) ∙ O.multiply-unit-left (pad2 x))

  multiply2-unit-right : (x : Complex2) → multiply2 x unit2 ≡ x
  multiply2-unit-right x =
    cong project2 (sym (pad2-multiply x unit2) ∙ O.multiply-unit-right (pad2 x))

  multiply4-unit-left : (x : Quaternion4) → multiply4 unit4 x ≡ x
  multiply4-unit-left x =
    cong project4 (sym (pad4-multiply unit4 x) ∙ O.multiply-unit-left (pad4 x))

  multiply4-unit-right : (x : Quaternion4) → multiply4 x unit4 ≡ x
  multiply4-unit-right x =
    cong project4 (sym (pad4-multiply x unit4) ∙ O.multiply-unit-right (pad4 x))

  -- The small norm identities are consequences of the existing8-square
  -- theorem through the actual embeddings, not independent solver repeats.
  norm2-multiplicative : (x y : Complex2) →
    norm2 (multiply2 x y) ≡ norm2 x · norm2 y
  norm2-multiplicative x y =
    sym (pad2-norm (multiply2 x y))
    ∙ cong O.norm (sym (pad2-multiply x y))
    ∙ O.norm-multiplicative (pad2 x) (pad2 y)
    ∙ cong₂ _·_ (pad2-norm x) (pad2-norm y)

  norm4-multiplicative : (x y : Quaternion4) →
    norm4 (multiply4 x y) ≡ norm4 x · norm4 y
  norm4-multiplicative x y =
    sym (pad4-norm (multiply4 x y))
    ∙ cong O.norm (sym (pad4-multiply x y))
    ∙ O.norm-multiplicative (pad4 x) (pad4 y)
    ∙ cong₂ _·_ (pad4-norm x) (pad4-norm y)

-- Exact integer input for future common finite-grid controls.
module IntegerControls = Over ℤCommRing

