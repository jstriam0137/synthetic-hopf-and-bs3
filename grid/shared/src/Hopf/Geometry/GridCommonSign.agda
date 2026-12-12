{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridCommonSign where

-- A concrete common sign exists on every pair of boundary cells for
-- the common radius-64 mesh, in each of dimensions 1, 2, 4 and 8.
-- This closes the finite nonempty-label input; it is not by itself a
-- realization theorem or a multiplication on a topological sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat as N
import Cubical.Data.Nat.Order as O
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
import Cubical.Data.Int as Z
import Cubical.Data.Int.Order as ZO
import Cubical.Data.Empty as Empty
open import Hopf.Spheres.Index using
  (AlgebraCase; real; complex; quaternionic; octonionic)
open import Hopf.Geometry.GridBoxes using (Side; low; high)
open import Hopf.Geometry.GridLabels using (HasLabel)
open import Hopf.Geometry.GridBoundary using (Boundary; labels-inside-boundary)
open import Hopf.Geometry.GridEnergy using (square; product-margin)
open import Hopf.Geometry.GridCoordinateBounds using (boundary-energy-lower)
open import Hopf.Geometry.GridPerturbation using (abs-positive-sum; abs-negative-sum)
import Hopf.Geometry.GridPerturbation as Perturbation
open import Hopf.Geometry.GridSigns using (HasSign)
import Hopf.Geometry.GridSigns as Signs

sign-of : ℤ → Side
sign-of (pos _) = high
sign-of (negsuc _) = low

stable-sign : (z z' : ℤ) (bound : ℕ) →
  bound O.< abs z → abs (z Z.- z') O.≤ bound → HasSign (sign-of z) z'
stable-sign (pos zero) z' bound margin close = Empty.rec (O.¬-<-zero margin)
stable-sign (pos (suc m)) (pos zero) bound margin close = Empty.rec (O.<-asym margin close)
stable-sign (pos (suc m)) (pos (suc n)) bound margin close = ZO.zero-<sucPos {l = n}
stable-sign (pos (suc m)) (negsuc n) bound margin close = Empty.rec
  (O.<-asym margin (O.≤-trans O.≤SumLeft
    (subst (O._≤ bound) (abs-positive-sum (suc m) (suc n)) close)))
stable-sign (negsuc m) (pos n) bound margin close = Empty.rec
  (O.<-asym margin (O.≤-trans O.≤SumLeft
    (subst (O._≤ bound) (abs-negative-sum (suc m) n) close)))
stable-sign (negsuc m) (negsuc n) bound margin close = ZO.negsuc<-zero {k = n}

module At (a : AlgebraCase) (radius : ℕ) where
  module G = Signs.At a radius
  module P = Perturbation.At a radius
  open G using (Grid; Choice; dimension; value; product-at; product-labels; CarrierRegion)
  open P using (variation-bound)

  Gap : Type₀
  Gap = dimension N.· square variation-bound O.< square radius N.· square radius

  reference : Choice
  reference _ = false

  common-sign : Gap → (p q : Grid) → Boundary p → Boundary q → HasLabel (product-labels p q)
  common-sign gap p q bp bq with
    product-margin a radius variation-bound (value p reference) (value q reference)
      (boundary-energy-lower radius p bp reference)
      (boundary-energy-lower radius q bq reference) gap
  ... | i , margin = i , sign-of (product-at p q reference reference i) ,
    λ b c → stable-sign (product-at p q reference reference i) (product-at p q b c i)
      variation-bound margin (P.product-diameter p q reference b reference c i)

  carrier-inside-boundary : Gap → (p q : Grid) → Boundary p → Boundary q →
    (r : Grid) → CarrierRegion p q r → Boundary r
  carrier-inside-boundary gap p q bp bq =
    labels-inside-boundary (product-labels p q) (common-sign gap p q bp bq)

-- These are constructive natural-order witnesses.  Only four integer
-- inequalities are normalized, never the grid's product cardinality.
radius64-gap : (a : AlgebraCase) → At.Gap a 64
radius64-gap real = 16760831 , refl
radius64-gap complex = 16646143 , refl
radius64-gap quaternionic = 15728639 , refl
radius64-gap octonionic = 8388607 , refl

module Mesh64 (a : AlgebraCase) where
  module G = Signs.At a 64
  module C = At a 64

  nonempty : (p q : G.Grid) → Boundary p → Boundary q → HasLabel (G.product-labels p q)
  nonempty = C.common-sign (radius64-gap a)

  inside-boundary : (p q : G.Grid) → Boundary p → Boundary q →
    (r : G.Grid) → G.CarrierRegion p q r → Boundary r
  inside-boundary = C.carrier-inside-boundary (radius64-gap a)
