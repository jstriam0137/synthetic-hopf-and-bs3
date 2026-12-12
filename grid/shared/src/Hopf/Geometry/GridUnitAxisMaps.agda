{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAxisMaps where

-- Actual rank-preserving unit-axis maps into the raw product grid.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (_+_; +-zero)
import Cubical.Data.Nat.Order as O
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoundary
import Hopf.Geometry.GridUnitFacets as Unit
import Hopf.Geometry.GridUnitCarrierData as Sides
import Hopf.Geometry.GridMultiplicationData as Data

unit-rank-zero : (a : AlgebraCase) → rank (Unit.unit-cell a) ≡ 0
unit-rank-zero real = refl
unit-rank-zero complex = refl
unit-rank-zero quaternionic = refl
unit-rank-zero octonionic = refl

module Construction (a : AlgebraCase) where
  module D = Data.Construction a
  module U = Sides.Construction a

  left-rank : (p : D.Grid) → D.ambient-rank (U.left-unit-input p) ≡ rank p
  left-rank p = cong (_+ rank p) (unit-rank-zero a)

  right-rank : (p : D.Grid) → D.ambient-rank (U.right-unit-input p) ≡ rank p
  right-rank p = cong (rank p +_) (unit-rank-zero a) ∙ +-zero (rank p)

  left-proper : {p q : D.Grid} → ProperFace p q →
    D.AmbientProper (U.left-unit-input p) (U.left-unit-input q)
  left-proper {p} {q} h = U.left-unit-face (fst h) ,
    subst2 O._<_ (sym (left-rank p)) (sym (left-rank q)) (snd h)

  right-proper : {p q : D.Grid} → ProperFace p q →
    D.AmbientProper (U.right-unit-input p) (U.right-unit-input q)
  right-proper {p} {q} h = U.right-unit-face (fst h) ,
    subst2 O._<_ (sym (right-rank p)) (sym (right-rank q)) (snd h)

  -- Target downward certificates are constructed from actual boundary
  -- validity; no surjectivity claim about arbitrary cell maps is needed.
  left-target-certificate : (p : D.Grid) → Boundary p →
    (q : D.AmbientInput) → D.AmbientFace q (U.left-unit-input p) → D.ValidInput q
  left-target-certificate p valid q h = D.valid-input-down h (U.left-unit-valid p valid)

  right-target-certificate : (p : D.Grid) → Boundary p →
    (q : D.AmbientInput) → D.AmbientFace q (U.right-unit-input p) → D.ValidInput q
  right-target-certificate p valid q h = D.valid-input-down h (U.right-unit-valid p valid)
