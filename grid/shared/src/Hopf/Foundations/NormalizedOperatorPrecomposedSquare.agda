{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedOperatorPrecomposedSquare where

-- The full normalized operator square, with its precomposed near face
-- certified once over neutral data. The ordinary Identity certificates
-- are constructors, so the resulting path has the original pointwise
-- formula and its entire normalization, without an extra transport term.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized; strictPrecomposeOperators)
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Foundations.NormalizedOperatorBoundaryPath as Boundary
import Hopf.Foundations.NormalizedOperatorSquare as Square
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductivePathEndpointCast as Endpoint

private
  variable ℓX ℓS ℓT ℓB : Level

module Construction {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {B : Type ℓB}
  (unit : X → S) (pre : S → T) (constant : X → B) where
  Before : Type _
  Before = NormalizedMap (λ x → pre (unit x)) constant
  After : Type _
  After = NormalizedMap unit constant

  map : Before → After
  map = strictPrecomposeNormalized unit pre constant
  maps : (b : Before) → Op.Operators (λ x → pre (unit x)) constant b →
    Op.Operators unit constant (map b)
  maps = strictPrecomposeOperators unit pre constant

  inputLine : {a b : Before} (comparison : a ≡ b)
    (operator : Op.Operators (λ x → pre (unit x)) constant b) (i : I) →
    Id.Identity {A = Op.Operators unit constant (map a)}
      (Boundary.Precompose.inputPrecompose unit pre constant comparison operator i)
      (maps a (Boundary.Construction.prepend (λ x → pre (unit x)) constant comparison operator))
  inputLine comparison operator i = Id.identity

  inputIdentity : {a b : Before} (comparison : a ≡ b)
    (operator : Op.Operators (λ x → pre (unit x)) constant b) →
    Id.Identity {A = Op.Operators unit constant (map a)}
      (Boundary.Construction.prepend unit constant (cong map comparison) (maps b operator))
      (maps a (Boundary.Construction.prepend (λ x → pre (unit x)) constant comparison operator))
  inputIdentity {a = a} {b = b} comparison operator =
    inputLine {a = a} {b = b} comparison operator i1

  path : {a b : Before} {c : After} (comparison : a ≡ b)
    (lower : map a ≡ c) (upper : map b ≡ c)
    (square : PathP (λ i → lower i ≡ upper i) (cong map comparison) refl)
    (operator : Op.Operators (λ x → pre (unit x)) constant b)
    {last : Op.Operators unit constant c}
    (operators : PathP (λ i → Op.Operators unit constant (upper i)) (maps b operator) last) →
    PathP (λ i → Op.Operators unit constant (lower i))
      (maps a (Boundary.Construction.prepend (λ x → pre (unit x)) constant comparison operator)) last
  path {a = a} {b = b} {c = c} comparison lower upper square operator {last = last} operators =
    Endpoint.cast {A = λ i → Op.Operators unit constant (lower i)}
      {a = Boundary.Construction.prepend unit constant (cong map comparison) (maps b operator)}
      {b = maps a (Boundary.Construction.prepend (λ x → pre (unit x)) constant comparison operator)}
      {c = last} {d = last}
      (inputIdentity {a = a} {b = b} comparison operator) Id.identity
      (Square.Structure.path unit constant {a = map a} {b = map b} {c = c}
        lower upper (cong map comparison) square {first = maps b operator} {last = last} operators)
