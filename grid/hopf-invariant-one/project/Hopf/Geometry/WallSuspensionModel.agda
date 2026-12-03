{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.WallSuspensionModel where

-- The rank-independent mapping-space part of iterated wall descent.
-- Every geometric pullback, coefficient equivalence and boundary path
-- is an explicit input.  Instantiating this skeleton is a separate theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Susp.Base
open import Cubical.HITs.Susp.Properties using (congSuspIso)
open import Cubical.HITs.Sn.Base using (S₊)
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.SuspensionDescent

private
  variable
    ℓZ ℓP ℓA ℓS ℓX : Level

record NormalizedChart (Z : Type ℓZ) (P : Type ℓP) (A : Type ℓA)
  (reference : P → A) : Type (ℓ-max ℓZ (ℓ-max ℓP ℓA)) where
  constructor normalizedChart
  field
    chart : (Z → P) ≃ A
    onConstants : (p : P) → equivFun chart (constantFunction p) ≡ reference p
open NormalizedChart public

emptyChart : {P : Type ℓP} {A : Type ℓA} (reference : P → A)
  → isContr A → NormalizedChart ⊥ P A reference
emptyChart {P = P} {A = A} reference c =
  normalizedChart (isoToEquiv e) (snd c ∘ reference)
  where
  open import Cubical.Foundations.Function using (_∘_)
  e : Iso (⊥ → P) A
  Iso.fun e _ = fst c
  Iso.inv e _ ()
  Iso.sec e a = snd c a
  Iso.ret e f = funExt λ ()

WallSphere : ℕ → Type₀
WallSphere zero = ⊥
WallSphere (suc n) = Susp (WallSphere n)

wallSphereIso : (n : ℕ) → Iso (WallSphere (suc n)) (S₊ n)
wallSphereIso zero = invIso BoolIsoSusp⊥
wallSphereIso (suc zero) =
  compIso (congSuspIso (wallSphereIso zero)) (invIso S¹IsoSuspBool)
wallSphereIso (suc (suc n)) = congSuspIso (wallSphereIso (suc n))

precomposeIso : {A : Type ℓA} {Z : Type ℓZ} {P : Type ℓP}
  → Iso A Z → Iso (Z → P) (A → P)
Iso.fun (precomposeIso e) f a = f (Iso.fun e a)
Iso.inv (precomposeIso e) f z = f (Iso.inv e z)
Iso.sec (precomposeIso e) f = funExt λ a → cong f (Iso.ret e a)
Iso.ret (precomposeIso e) f = funExt λ z → cong f (Iso.sec e z)

module Tower {ℓ : Level} (P : Type ℓ)
  (Section : ℕ → Type ℓ)
  (reference : (n : ℕ) → P → Section n)
  where

  record Step (n : ℕ) : Type (ℓ-suc ℓ) where
    field
      Left Right : Type ℓ
      toLeft : Section (suc n) → Left
      toRight : Section (suc n) → Right
      leftBoundary : Left → Section n
      rightBoundary : Right → Section n
      square : (a : Section (suc n))
        → leftBoundary (toLeft a) ≡ rightBoundary (toRight a)
      pullback : IsPullback {lb = leftBoundary} {rb = rightBoundary}
        toLeft toRight square
      leftGood : isEquiv (λ p → toLeft (reference (suc n) p))
      rightGood : isEquiv (λ p → toRight (reference (suc n) p))
      boundaryReference : (p : P)
        → reference n p ≡ leftBoundary (toLeft (reference (suc n) p))
  open Step

  module Construction (base : isContr (Section zero)) (steps : (n : ℕ) → Step n) where

    wallModel : (n : ℕ) → NormalizedChart (WallSphere n) P (Section n) (reference n)
    wallModel zero = emptyChart (reference zero) base
    wallModel (suc n) = normalizedChart D.suspensionModel D.suspensionConstant
      where
      d = steps n
      previous = wallModel n
      module D = Descent
        (toLeft d) (toRight d) (leftBoundary d) (rightBoundary d)
        (square d) (pullback d) (reference (suc n)) (leftGood d) (rightGood d)
        (chart previous) (λ p → onConstants previous p ∙ boundaryReference d p)

    sphereModel : (n : ℕ) → NormalizedChart (S₊ n) P
      (Section (suc n)) (reference (suc n))
    sphereModel n = normalizedChart
      (compEquiv (isoToEquiv (precomposeIso (wallSphereIso n))) (chart (wallModel (suc n))))
      (onConstants (wallModel (suc n)))

productFunctionIso : {S : Type ℓS} {Z : Type ℓZ} {X : Type ℓX}
  → Iso (S × Z → X) (S → Z → X)
Iso.fun productFunctionIso f s z = f (s , z)
Iso.inv productFunctionIso f (s , z) = f s z
Iso.sec productFunctionIso f = refl
Iso.ret productFunctionIso f = refl

productChart : {S : Type ℓS} {Z : Type ℓZ} {X : Type ℓX} {A : Type ℓA}
  (reference : (Z → X) → A)
  → NormalizedChart S (Z → X) A reference
  → (S × Z → X) ≃ A
productChart reference model = compEquiv (isoToEquiv productFunctionIso) (chart model)

productChartConstant : {S : Type ℓS} {Z : Type ℓZ} {X : Type ℓX} {A : Type ℓA}
  (reference : (Z → X) → A)
  (model : NormalizedChart S (Z → X) A reference)
  → (x : X) → equivFun (productChart reference model) (constantFunction x)
    ≡ reference (constantFunction x)
productChartConstant reference model x = onConstants model (constantFunction x)
