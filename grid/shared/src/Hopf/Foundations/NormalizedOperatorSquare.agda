{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedOperatorSquare where

-- Extend an actual square of complete normalized boundary maps by an
-- actual dependent family of cell operators. The entire resulting
-- operator path is literal under precomposition of its input.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized; strictPrecomposeOperators)
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Foundations.NormalizedOperatorBoundaryPath as Boundary

private
  variable ℓX ℓS ℓT ℓB : Level

module Structure {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) where

  path : {a b c : NormalizedMap unit constant} (lower : a ≡ c) (upper : b ≡ c)
    (base : a ≡ b) (square : PathP (λ i → lower i ≡ upper i) base refl)
    {first : Op.Operators unit constant b} {last : Op.Operators unit constant c}
    (operators : PathP (λ i → Op.Operators unit constant (upper i)) first last) →
    PathP (λ i → Op.Operators unit constant (lower i))
      (Boundary.Construction.prepend unit constant base first) last
  path {a = a} {b = b} {c = c} lower upper base square {first = first} {last = last} operators i =
    (λ s → hcomp
      (λ k → λ { (i = i0) → fst start s
                 ; (i = i1) → fst (finish k) s })
      (fst (moving i) s)) ,
    (λ x j → hcomp
      (λ k → λ { (i = i0) → snd start x j
                 ; (i = i1) → snd (finish k) x j
                 ; (j = i0) → x , refl })
      (snd (moving i) x j))
    where
    start : Op.Operators unit constant a
    start = Boundary.Construction.prepend unit constant base first
    moving : (i : I) → Op.Operators unit constant (lower i)
    moving i = Boundary.Construction.prepend unit constant (square i) (operators i)
    finish : Boundary.Construction.prepend unit constant refl last ≡ last
    finish = Boundary.Construction.path unit constant refl last

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
  (unit : X → S) (pre : S → T) (constant : X → B) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  map = strictPrecomposeNormalized unit pre constant
  maps = strictPrecomposeOperators unit pre constant

  natural : {a b c : NormalizedMap (λ x → pre (unit x)) constant}
    (lower : a ≡ c) (upper : b ≡ c) (base : a ≡ b)
    (square : PathP (λ i → lower i ≡ upper i) base refl)
    {first : Op.Operators (λ x → pre (unit x)) constant b}
    {last : Op.Operators (λ x → pre (unit x)) constant c}
    (operators : PathP (λ i → Op.Operators (λ x → pre (unit x)) constant (upper i)) first last) →
    Path
      (PathP (λ i → Op.Operators unit constant (map (lower i)))
        (Boundary.Construction.prepend unit constant (cong map base) (maps b first)) (maps c last))
      (λ i → maps (lower i) (Before.path lower upper base square operators i))
      (After.path (cong map lower) (cong map upper) (cong map base)
        (λ i j → map (square i j)) (λ i → maps (upper i) (operators i)))
  natural lower upper base square operators = refl
