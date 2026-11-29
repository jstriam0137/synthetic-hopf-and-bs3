{-# OPTIONS --safe --cubical --guardedness #-}
module IteratedLowerDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.HITs.Join using (join; inl)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.CayleyDickson as CD
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import LowerCayleyDickson as Lower

open Stage using (C; C-point; Real; encode; decode; conjugate; negative)

circle-product : C → C → C
circle-product x y = decode (Lower.multiply (encode x) (encode y))

abstract
  products : Stage.multiply ≡ circle-product
  products i x y = decode (Lower.agrees (encode x) (encode y) (~ i))

-- Dependently transport the chosen histories together with their operation.
-- This also determines the mixed cell in the next use of Double.
private
  record Laws (m : C → C → C) : Type₀ where
    field
      left : (x : C) → m C-point x ≡ x
      right : (x : C) → m x C-point ≡ x
      neg : (x y : C) → m x (negative y) ≡ negative (m x y)
      inv : (x : C) → m (conjugate x) x ≡ C-point
      star : (x y : C) → conjugate (m x y) ≡ m (conjugate y) (conjugate x)
      assoc : (x y z : C) → m (m x y) z ≡ m x (m y z)

  chosen : Laws Stage.multiply
  chosen .Laws.left = Stage.unit-left
  chosen .Laws.right = Stage.unit-right
  chosen .Laws.neg = Stage.factor-negative
  chosen .Laws.inv = Stage.conjugate-inverse
  chosen .Laws.star = Stage.conjugate-product
  chosen .Laws.assoc = Stage.associate

  along : (i : I) → Laws (products i)
  along i = transp (λ j → Laws (products (i ∧ j))) (~ i) chosen

  seed : I → CD.Imaginaroid Real
  seed i .CD.Imaginaroid.reflect = Stage.real-negative
  seed i .CD.Imaginaroid.reflect-involutive = S.invSusp²
  seed i .CD.Imaginaroid.multiply = products i
  seed i .CD.Imaginaroid.unit-left = along i .Laws.left
  seed i .CD.Imaginaroid.unit-right = along i .Laws.right
  seed i .CD.Imaginaroid.factor-negative = along i .Laws.neg
  seed i .CD.Imaginaroid.conjugate-inverse = along i .Laws.inv
  seed i .CD.Imaginaroid.conjugate-product = along i .Laws.star

  module At (i : I) = CD.Double Real (seed i) (along i .Laws.assoc)

module Twice = At i1

next-product : Stage.quaternionic-multiply ≡ Twice.multiply
next-product i = At.multiply i

next-left : PathP (λ i → (x : join C C) → next-product i (inl C-point) x ≡ x)
  Stage.quaternionic-unit-left Twice.unit-left
next-left i = At.unit-left i

next-right : PathP (λ i → (x : join C C) → next-product i x (inl C-point) ≡ x)
  Stage.quaternionic-unit-right Twice.unit-right
next-right i = At.unit-right i

sphere-product : I → S₊ 3 → S₊ 3 → S₊ 3
sphere-product i x y = Stage.join-circles-sphere3 .fst .fst (next-product i
  (invEq (Stage.join-circles-sphere3 .fst) x) (invEq (Stage.join-circles-sphere3 .fst) y))

private
  left : (i : I) (x : S₊ 3) → sphere-product i (ptSn 3) x ≡ x
  left i = transp (λ j → (x : S₊ 3) → sphere-product (i ∧ j) (ptSn 3) x ≡ x) (~ i) Stage.sphere3-unit-left
  right : (i : I) (x : S₊ 3) → sphere-product i x (ptSn 3) ≡ x
  right i = transp (λ j → (x : S₊ 3) → sphere-product (i ∧ j) x (ptSn 3) ≡ x) (~ i) Stage.sphere3-unit-right

  module Assembly (i : I) = Hopf.Construction (S₊∙ 3) (sphere-product i) (left i) (right i)
    (isConnectedSubtr 2 2 (sphereConnected 3))

module IteratedHopf = Assembly i1

families : Stage.quaternionic-hopf ≡ IteratedHopf.Family
families i = Assembly.Family i

iterated-total : Σ (S₊ 4) IteratedHopf.Family ≃ S₊ 7
iterated-total = compEquiv IteratedHopf.total-join (joinSphereEquiv∙ 3 3 .fst)

projection : S₊ 7 → S₊ 4
projection x = fst (invEq iterated-total x)

private
  change-total : Σ (S₊ 4) Stage.quaternionic-hopf ≃ Σ (S₊ 4) IteratedHopf.Family
  change-total = Σ-cong-equiv-snd (λ x → pathToEquiv (λ i → families i x))

source-coordinate : S₊ 7 ≃ S₊ 7
source-coordinate = compEquiv (invEquiv (Stage.quaternionic-hopf-total .fst)) (compEquiv change-total iterated-total)

over-base : (x : S₊ 7) → projection (source-coordinate .fst x) ≡ Stage.quaternionic-hopf-map .fst x
over-base x = cong fst (retEq iterated-total (change-total .fst (invEq (Stage.quaternionic-hopf-total .fst) x)))
