{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.GluedDrawings where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sigma
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.Physical.MarkedMaps as M

private
  variable ℓG ℓT ℓZ ℓY ℓI : Level

module Faces {G : Type ℓG} {T : Type ℓT} {Z : Type ℓZ} {Y : Type ℓY}
  (boundary : T × Z → G) (graph : G → Y) where
  Total = P.Pushout boundary fst
  filling : (center : T → Y) → ((t : T) (z : Z) → graph (boundary (t , z)) ≡ center t) → Total → Y
  filling center radius (P.inl g) = graph g
  filling center radius (P.inr t) = center t
  filling center radius (P.push (t , z) i) = radius t z i

  module Comparison (a d : T → Y)
    (axial : (t : T) (z : Z) → graph (boundary (t , z)) ≡ a t)
    (diagonal : (t : T) (z : Z) → graph (boundary (t , z)) ≡ d t)
    (between : (t : T) → a t ≡ d t)
    (shared : (t : T) (z : Z) → axial t z ∙ between t ≡ diagonal t z) where
    homotopy : (x : Total) → filling a axial x ≡ filling d diagonal x
    homotopy (P.inl g) = refl
    homotopy (P.inr t) = between t
    homotopy (P.push (t , z) i) j = compPath→Square (shared t z ∙ lUnit (diagonal t z)) i j
    on-graph : (v : G) → homotopy (P.inl v) ≡ refl
    on-graph v = refl

    marked : {I : Type ℓI} (src : I → G) (target : I → Y)
      (mark : (b : I) → graph (src b) ≡ target b)
      → M.Compare {src = P.inl ∘ src} {dst = target} (filling a axial , mark) (filling d diagonal , mark)
    marked src target mark = homotopy , λ b → sym (lUnit (mark b))
