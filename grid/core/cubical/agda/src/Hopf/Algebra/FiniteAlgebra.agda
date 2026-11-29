{-# OPTIONS --safe --cubical #-}
module Hopf.Algebra.FiniteAlgebra where

-- One actual coordinate algebra API in dimensions 1, 2, 4 and 8.
-- Norm/unit proofs are reused from the pure finite algebra certificates;
-- this module supplies no topological realization or H-space on S⁷.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
import Cubical.Algebra.CommRing.Properties as Ring
open import Hopf.Spheres.Index using
  (AlgebraCase; real; complex; quaternionic; octonionic; coordinate-dimension)
import Hopf.Algebra.InstanceOctonionCertificates as Octonion
import Hopf.Algebra.InstanceSubalgebras as Sub

module Over {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  module O = Octonion.Orthogonal8 R
  module Q = Sub.Over R
  module T = Ring.CommRingTheory R

  Carrier : AlgebraCase → Type ℓ
  Carrier real = fst R
  Carrier complex = Q.Complex2
  Carrier quaternionic = Q.Quaternion4
  Carrier octonionic = O.Vector8

  Coordinates : AlgebraCase → Type ℓ
  Coordinates a = F.Fin (coordinate-dimension a) → fst R

  coordinates : (a : AlgebraCase) → Carrier a → Coordinates a
  coordinates real x (F.zero) = x
  coordinates complex x (F.zero) = Q.c0 x
  coordinates complex x (F.suc (F.zero)) = Q.c1 x
  coordinates quaternionic x (F.zero) = Q.q0 x
  coordinates quaternionic x (F.suc (F.zero)) = Q.q1 x
  coordinates quaternionic x (F.suc (F.suc (F.zero))) = Q.q2 x
  coordinates quaternionic x (F.suc (F.suc (F.suc (F.zero)))) = Q.q3 x
  coordinates octonionic x (F.zero) = O.v0 x
  coordinates octonionic x (F.suc (F.zero)) = O.v1 x
  coordinates octonionic x (F.suc (F.suc (F.zero))) = O.v2 x
  coordinates octonionic x (F.suc (F.suc (F.suc (F.zero)))) = O.v3 x
  coordinates octonionic x (F.suc (F.suc (F.suc (F.suc (F.zero))))) = O.v4 x
  coordinates octonionic x (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))) = O.v5 x
  coordinates octonionic x (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero))))))) = O.v6 x
  coordinates octonionic x (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))))) = O.v7 x

  from-coordinates : (a : AlgebraCase) → Coordinates a → Carrier a
  from-coordinates real v = v F.zero
  from-coordinates complex v = Q.complex (v F.zero) (v (F.suc F.zero))
  from-coordinates quaternionic v = Q.quaternion (v (F.zero)) (v (F.suc (F.zero))) (v (F.suc (F.suc (F.zero)))) (v (F.suc (F.suc (F.suc (F.zero)))))
  from-coordinates octonionic v = O.vec8 (v (F.zero)) (v (F.suc (F.zero))) (v (F.suc (F.suc (F.zero)))) (v (F.suc (F.suc (F.suc (F.zero))))) (v (F.suc (F.suc (F.suc (F.suc (F.zero)))))) (v (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero))))))) (v (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))))) (v (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))))))

  coordinates-from : (a : AlgebraCase) (v : Coordinates a) →
    coordinates a (from-coordinates a v) ≡ v
  coordinates-from real v = funExt λ
    { (F.zero) → refl
    }
  coordinates-from complex v = funExt λ
    { (F.zero) → refl
    ; (F.suc (F.zero)) → refl
    }
  coordinates-from quaternionic v = funExt λ
    { (F.zero) → refl
    ; (F.suc (F.zero)) → refl
    ; (F.suc (F.suc (F.zero))) → refl
    ; (F.suc (F.suc (F.suc (F.zero)))) → refl
    }
  coordinates-from octonionic v = funExt λ
    { (F.zero) → refl
    ; (F.suc (F.zero)) → refl
    ; (F.suc (F.suc (F.zero))) → refl
    ; (F.suc (F.suc (F.suc (F.zero)))) → refl
    ; (F.suc (F.suc (F.suc (F.suc (F.zero))))) → refl
    ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))) → refl
    ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero))))))) → refl
    ; (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc (F.zero)))))))) → refl
    }

  from-coordinates-to : (a : AlgebraCase) (x : Carrier a) →
    from-coordinates a (coordinates a x) ≡ x
  from-coordinates-to real x = refl
  from-coordinates-to complex x = refl
  from-coordinates-to quaternionic x = refl
  from-coordinates-to octonionic x = refl

  coordinate-equivalence : (a : AlgebraCase) → Carrier a ≃ Coordinates a
  coordinate-equivalence a = isoToEquiv
    (iso (coordinates a) (from-coordinates a) (coordinates-from a) (from-coordinates-to a))

  unit : (a : AlgebraCase) → Carrier a
  unit real = 1r
  unit complex = Q.unit2
  unit quaternionic = Q.unit4
  unit octonionic = O.unit-vector

  multiply : (a : AlgebraCase) → Carrier a → Carrier a → Carrier a
  multiply real = _·_
  multiply complex = Q.multiply2
  multiply quaternionic = Q.multiply4
  multiply octonionic = O.multiply

  norm : (a : AlgebraCase) → Carrier a → fst R
  norm real x = x · x
  norm complex = Q.norm2
  norm quaternionic = Q.norm4
  norm octonionic = O.norm

  norm-multiplicative : (a : AlgebraCase) (x y : Carrier a) →
    norm a (multiply a x y) ≡ norm a x · norm a y
  norm-multiplicative real x y = T.·CommAssocSwap x y x y
  norm-multiplicative complex = Q.norm2-multiplicative
  norm-multiplicative quaternionic = Q.norm4-multiplicative
  norm-multiplicative octonionic = O.norm-multiplicative

  unit-left : (a : AlgebraCase) (x : Carrier a) → multiply a (unit a) x ≡ x
  unit-left real = ·IdL
  unit-left complex = Q.multiply2-unit-left
  unit-left quaternionic = Q.multiply4-unit-left
  unit-left octonionic = O.multiply-unit-left

  unit-right : (a : AlgebraCase) (x : Carrier a) → multiply a x (unit a) ≡ x
  unit-right real = ·IdR
  unit-right complex = Q.multiply2-unit-right
  unit-right quaternionic = Q.multiply4-unit-right
  unit-right octonionic = O.multiply-unit-right

  private
    accumulate-squares : (n : ℕ) → fst R → (F.Fin n → fst R) → fst R
    accumulate-squares zero acc v = acc
    accumulate-squares (suc n) acc v =
      accumulate-squares n (acc + v F.zero · v F.zero) (λ i → v (F.suc i))

  sum-squares : {n : ℕ} → (F.Fin n → fst R) → fst R
  sum-squares {zero} v = 0r
  sum-squares {suc n} v =
    accumulate-squares n (v F.zero · v F.zero) (λ i → v (F.suc i))

  norm-coordinates : (a : AlgebraCase) (x : Carrier a) →
    norm a x ≡ sum-squares (coordinates a x)
  norm-coordinates real x = refl
  norm-coordinates complex x = refl
  norm-coordinates quaternionic x = refl
  norm-coordinates octonionic x = refl

  vector-product : (a : AlgebraCase) → Coordinates a → Coordinates a → Coordinates a
  vector-product a x y = coordinates a (multiply a (from-coordinates a x) (from-coordinates a y))

  vector-norm : (a : AlgebraCase) → Coordinates a → fst R
  vector-norm a v = norm a (from-coordinates a v)

  vector-norm-squares : (a : AlgebraCase) (v : Coordinates a) →
    vector-norm a v ≡ sum-squares v
  vector-norm-squares a v = norm-coordinates a (from-coordinates a v) ∙
    cong sum-squares (coordinates-from a v)

  vector-norm-multiplicative : (a : AlgebraCase) (x y : Coordinates a) →
    vector-norm a (vector-product a x y) ≡ vector-norm a x · vector-norm a y
  vector-norm-multiplicative a x y =
    cong (norm a) (from-coordinates-to a (multiply a (from-coordinates a x) (from-coordinates a y))) ∙
    norm-multiplicative a (from-coordinates a x) (from-coordinates a y)

-- The geometric implementation uses these exact integral operations.
module Integer = Over ℤCommRing
