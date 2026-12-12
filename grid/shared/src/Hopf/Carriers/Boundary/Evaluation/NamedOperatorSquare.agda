{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Evaluation.NamedOperatorSquare where

open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.NormalizedOperatorBoundaryPath as Boundary
import Hopf.Foundations.NormalizedOperatorPrecomposedSquare as Standard

module Construction {ℓ : Level} {X S T B : Type ℓ}
  (unit : X → S) (pre : S → T) (constant : X → B) where
  module St = Standard.Construction unit pre constant
  record Interface (targetUnit : X → T) : Type ℓ where
    field
      transform : NormalizedMap targetUnit constant → St.After
      transformOperator : (b : NormalizedMap targetUnit constant) → Op.Operators targetUnit constant b →
        Op.Operators unit constant (transform b)
      solve : {a b : NormalizedMap targetUnit constant} {c : St.After} (comparison : a ≡ b)
        (lower : transform a ≡ c) (upper : transform b ≡ c)
        (square : PathP (λ i → lower i ≡ upper i) (cong transform comparison) refl)
        (operator : Op.Operators targetUnit constant b) {last : Op.Operators unit constant c}
        (operators : PathP (λ i → Op.Operators unit constant (upper i)) (transformOperator b operator) last) →
        PathP (λ i → Op.Operators unit constant (lower i))
          (transformOperator a (Boundary.Construction.prepend targetUnit constant comparison operator)) last
  standard : Interface (λ x → pre (unit x))
  Interface.transform standard = St.map
  Interface.transformOperator standard = St.maps
  Interface.solve standard = St.path
  named : (targetUnit : X → T) → Id.Identity (λ x → pre (unit x)) targetUnit → Interface targetUnit
  named targetUnit e = Id.cast Interface e standard
