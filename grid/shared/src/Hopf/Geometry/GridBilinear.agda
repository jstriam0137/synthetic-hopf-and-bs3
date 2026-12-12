{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridBilinear where

-- Bilinearity of the exact four integer products.  The complex and
-- quaternionic laws are inherited through the checked octonion padding
-- maps, so no new reflected polynomial computations are required here.
open import Cubical.Foundations.Prelude
import Cubical.Data.FinData as F
open import Cubical.Data.Int using (ℤ)
import Cubical.Data.Int as Z
open import Hopf.Spheres.Index using
  (AlgebraCase; real; complex; quaternionic; octonionic; coordinate-dimension)
import Hopf.Algebra.FiniteAlgebra as Algebra
module A = Algebra.Integer
module O = A.O
module Q = A.Q

carrier-add : (a : AlgebraCase) → A.Carrier a → A.Carrier a → A.Carrier a
carrier-add real = Z._+_
carrier-add complex x y = Q.complex (Q.c0 x Z.+ Q.c0 y) (Q.c1 x Z.+ Q.c1 y)
carrier-add quaternionic x y = Q.quaternion
  (Q.q0 x Z.+ Q.q0 y) (Q.q1 x Z.+ Q.q1 y) (Q.q2 x Z.+ Q.q2 y) (Q.q3 x Z.+ Q.q3 y)
carrier-add octonionic = O.add-vector

carrier-product-add-left : (a : AlgebraCase) (x y z : A.Carrier a) →
  A.multiply a (carrier-add a x y) z ≡ carrier-add a (A.multiply a x z) (A.multiply a y z)
carrier-product-add-left real = Z.·DistL+
carrier-product-add-left complex x y z = cong Q.project2
  (sym (Q.pad2-multiply (carrier-add complex x y) z) ∙
    O.multiply-add-left (Q.pad2 x) (Q.pad2 y) (Q.pad2 z) ∙
    cong₂ O.add-vector (Q.pad2-multiply x z) (Q.pad2-multiply y z))
carrier-product-add-left quaternionic x y z = cong Q.project4
  (sym (Q.pad4-multiply (carrier-add quaternionic x y) z) ∙
    O.multiply-add-left (Q.pad4 x) (Q.pad4 y) (Q.pad4 z) ∙
    cong₂ O.add-vector (Q.pad4-multiply x z) (Q.pad4-multiply y z))
carrier-product-add-left octonionic = O.multiply-add-left

carrier-product-add-right : (a : AlgebraCase) (x y z : A.Carrier a) →
  A.multiply a x (carrier-add a y z) ≡ carrier-add a (A.multiply a x y) (A.multiply a x z)
carrier-product-add-right real = Z.·DistR+
carrier-product-add-right complex x y z = cong Q.project2
  (sym (Q.pad2-multiply x (carrier-add complex y z)) ∙
    O.multiply-add-right (Q.pad2 x) (Q.pad2 y) (Q.pad2 z) ∙
    cong₂ O.add-vector (Q.pad2-multiply x y) (Q.pad2-multiply x z))
carrier-product-add-right quaternionic x y z = cong Q.project4
  (sym (Q.pad4-multiply x (carrier-add quaternionic y z)) ∙
    O.multiply-add-right (Q.pad4 x) (Q.pad4 y) (Q.pad4 z) ∙
    cong₂ O.add-vector (Q.pad4-multiply x y) (Q.pad4-multiply x z))
carrier-product-add-right octonionic = O.multiply-add-right

vector-add vector-subtract : {a : AlgebraCase} → A.Coordinates a → A.Coordinates a → A.Coordinates a
vector-add x y i = x i Z.+ y i
vector-subtract x y i = x i Z.- y i

from-add : (a : AlgebraCase) (x y : A.Coordinates a) →
  A.from-coordinates a (vector-add x y) ≡ carrier-add a (A.from-coordinates a x) (A.from-coordinates a y)
from-add real x y = refl
from-add complex x y = refl
from-add quaternionic x y = refl
from-add octonionic x y = refl

coordinates-add : (a : AlgebraCase) (x y : A.Carrier a) →
  A.coordinates a (carrier-add a x y) ≡ vector-add (A.coordinates a x) (A.coordinates a y)
coordinates-add real x y = funExt λ { F.zero → refl }
coordinates-add complex x y = funExt λ { F.zero → refl ; (F.suc F.zero) → refl }
coordinates-add quaternionic x y = funExt λ
  { F.zero → refl
  ; (F.suc F.zero) → refl
  ; (F.suc (F.suc F.zero)) → refl
  ; (F.suc (F.suc (F.suc F.zero))) → refl
  }
coordinates-add octonionic x y = funExt λ
  { F.zero → refl
  ; (F.suc F.zero) → refl
  ; (F.suc (F.suc F.zero)) → refl
  ; (F.suc (F.suc (F.suc F.zero))) → refl
  ; (F.suc (F.suc (F.suc (F.suc F.zero)))) → refl
  ; (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))) → refl
  ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))) → refl
  ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))) → refl
  }

product-add-left : (a : AlgebraCase) (x y z : A.Coordinates a) →
  A.vector-product a (vector-add x y) z ≡
  vector-add (A.vector-product a x z) (A.vector-product a y z)
product-add-left a x y z = cong (A.coordinates a)
  (cong (λ t → A.multiply a t (A.from-coordinates a z)) (from-add a x y) ∙
    carrier-product-add-left a (A.from-coordinates a x) (A.from-coordinates a y) (A.from-coordinates a z)) ∙
  coordinates-add a (A.multiply a (A.from-coordinates a x) (A.from-coordinates a z))
    (A.multiply a (A.from-coordinates a y) (A.from-coordinates a z))

product-add-right : (a : AlgebraCase) (x y z : A.Coordinates a) →
  A.vector-product a x (vector-add y z) ≡
  vector-add (A.vector-product a x y) (A.vector-product a x z)
product-add-right a x y z = cong (A.coordinates a)
  (cong (A.multiply a (A.from-coordinates a x)) (from-add a y z) ∙
    carrier-product-add-right a (A.from-coordinates a x) (A.from-coordinates a y) (A.from-coordinates a z)) ∙
  coordinates-add a (A.multiply a (A.from-coordinates a x) (A.from-coordinates a y))
    (A.multiply a (A.from-coordinates a x) (A.from-coordinates a z))

vector-split : {a : AlgebraCase} (x y : A.Coordinates a) → vector-add (vector-subtract x y) y ≡ x
vector-split x y = funExt λ i → Z.minusPlus (y i) (x i)

product-coordinate-difference : (a : AlgebraCase) (x x' y y' : A.Coordinates a)
  (i : F.Fin (coordinate-dimension a)) →
  A.vector-product a x y i Z.- A.vector-product a x' y' i ≡
  A.vector-product a (vector-subtract x x') y i Z.+ A.vector-product a x' (vector-subtract y y') i
product-coordinate-difference a x x' y y' i =
  cong (Z._- q) (first-leg ∙ cong (Z._+_ u) second-leg) ∙
    cong (Z._- q) (Z.+Assoc u v q) ∙ Z.plusMinus q (u Z.+ v)
  where
  p = A.vector-product a x y i
  q = A.vector-product a x' y' i
  u = A.vector-product a (vector-subtract x x') y i
  v = A.vector-product a x' (vector-subtract y y') i
  middle = A.vector-product a x' y i
  first-leg : p ≡ u Z.+ middle
  first-leg = cong (λ z → A.vector-product a z y i) (sym (vector-split x x')) ∙
    cong (λ z → z i) (product-add-left a (vector-subtract x x') x' y)
  second-leg : middle ≡ v Z.+ q
  second-leg = cong (λ z → A.vector-product a x' z i) (sym (vector-split y y')) ∙
    cong (λ z → z i) (product-add-right a x' (vector-subtract y y') y')
