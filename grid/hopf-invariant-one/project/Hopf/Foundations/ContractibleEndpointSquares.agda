{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.ContractibleEndpointSquares where

-- A complete filler space may be contractible even when the space of
-- its projected top faces is not. This lemma composes squares only in
-- the supplied contractible space and retains the specified top cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

private
  variable ℓ : Level

abstract
  pathOverSquare : {A : Type ℓ} → isContr A →
    (left right : I → A) (first : left i0 ≡ right i0) (last : left i1 ≡ right i1) →
    PathP (λ i → left i ≡ right i) first last
  pathOverSquare contractible left right first last = isProp→PathP
    (λ i → isProp→isSet (isContr→isProp contractible) (left i) (right i)) first last

module Construction {A : Type ℓ} (contractible : isContr A) (start : A) where
  EndpointSquare : {a b : A} (edge : a ≡ b) → start ≡ a → start ≡ b → Type ℓ
  EndpointSquare edge first second = PathP (λ i → start ≡ edge i) first second

  squaresProp : {a b : A} (edge : a ≡ b) (first : start ≡ a) (second : start ≡ b) →
    isProp (EndpointSquare edge first second)
  squaresProp {b = b} edge first second = isOfHLevelPathP 1
    (isProp→isSet (isContr→isProp contractible) start b) first second

  abstract
    squareFamilyPath : (edges : I → I → A)
      (first : (k : I) → start ≡ edges k i0)
      (last : (k : I) → start ≡ edges k i1)
      (before : PathP (λ i → start ≡ edges i0 i) (first i0) (last i0))
      (after : PathP (λ i → start ≡ edges i1 i) (first i1) (last i1)) →
      PathP (λ k → PathP (λ i → start ≡ edges k i) (first k) (last k)) before after
    squareFamilyPath edges first last before after = isProp→PathP
      (λ k → isOfHLevelPathP 1
        (isProp→isSet (isContr→isProp contractible) start (edges k i1))
        (first k) (last k)) before after

    composeCoherence : {a b c : A}
      (firstEdge : a ≡ b) (secondEdge : b ≡ c) (wholeEdge : a ≡ c)
      (triangle : firstEdge ∙ secondEdge ≡ wholeEdge)
      (first : start ≡ a) (middle : start ≡ b) (last : start ≡ c)
      (firstSquare : EndpointSquare firstEdge first middle)
      (secondSquare : EndpointSquare secondEdge middle last)
      (wholeSquare : EndpointSquare wholeEdge first last) →
      PathP (λ k → EndpointSquare (triangle k) first last)
        (compPathP' {B = λ a → start ≡ a} firstSquare secondSquare)
        wholeSquare
    composeCoherence firstEdge secondEdge wholeEdge triangle first middle last
      firstSquare secondSquare wholeSquare = isProp→PathP
      (λ k → squaresProp (triangle k) first last)
      (compPathP' {B = λ a → start ≡ a} firstSquare secondSquare)
      wholeSquare
