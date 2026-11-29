{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.ComplexGenerator where

-- Generator compatibility for the ACTUAL uniform complex Hopf projection.
-- The quotient equivalence is the one already checked in GroupSpecification.
-- Its opaque wrapper is accompanied by an equality to that exact equivalence.
-- Freudenthal surjectivity and the uniqueness of Z -> Z/2 reduction avoid
-- any new comparison hypothesis or normalization of the large quotient map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Fin.Literals
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn
  using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapπ'; suspMapπ'Hom; isSurjectiveSuspMap)
import BrunerieDiagnostic.UniformCircle as UniformCircle
import BrunerieDiagnostic.GroupSpecification as GroupSpecification
open import HopfStable.IntegerModTwo
open import HopfStable.PositiveHopf
  using (degree-basis; degree-basis-at-one; degree-basis-agrees)

abstract
  presentation : GroupEquiv (π'Gr 3 (S₊∙ 3)) (ℤGroup/ 2)
  presentation = GroupSpecification.reproduced-pi4S3

  presentation-agrees : presentation ≡ GroupSpecification.reproduced-pi4S3
  presentation-agrees = refl

complex-suspension : GroupHom (π'Gr 2 (S₊∙ 2)) (π'Gr 3 (S₊∙ 3))
complex-suspension = suspMapπ'Hom 2

complex-suspension-surjective : isSurjective complex-suspension
complex-suspension-surjective = isSurjectiveSuspMap 0

module Construction (e : S¹) (raw : S¹ → S¹ → S¹)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Uniform = UniformCircle.Construction e raw leftAtUnit rightAtUnit

  uniform-hopf-class : π' 3 (S₊∙ 2)
  uniform-hopf-class = ∣ Uniform.projection-pointed ∣₂

  uniform-suspended-hopf-class : π' 4 (S₊∙ 3)
  uniform-suspended-hopf-class = suspMapπ' 2 uniform-hopf-class

  abstract
    basis-agrees-with-calibrated-degree :
      Uniform.uniform-basis ≡
        compGroupEquiv (degree-basis 2) Uniform.projection-pi3-equivalence
    basis-agrees-with-calibrated-degree =
      Uniform.uniform-basis-agrees-with-projection
      ∙ sym (cong (λ basis → compGroupEquiv basis Uniform.projection-pi3-equivalence)
                  (degree-basis-agrees 2))

  abstract
    basis-one-is-actual-projection :
      equivFun (fst Uniform.uniform-basis) (pos 1) ≡ uniform-hopf-class
    basis-one-is-actual-projection =
      cong (λ basis → equivFun (fst basis) (pos 1))
        basis-agrees-with-calibrated-degree
      ∙ cong (equivFun (fst Uniform.projection-pi3-equivalence)) (degree-basis-at-one 2)
      ∙ cong ∣_∣₂ (∘∙-idˡ Uniform.projection-pointed)

  integer-to-pi4 : GroupHom ℤGroup (π'Gr 3 (S₊∙ 3))
  integer-to-pi4 = compGroupHom
    (GroupEquiv→GroupHom Uniform.uniform-basis) complex-suspension

  integer-to-pi4-surjective : isSurjective integer-to-pi4
  integer-to-pi4-surjective = compSurjective
    (GroupEquiv→GroupHom Uniform.uniform-basis) complex-suspension
    (equivalence-is-surjective Uniform.uniform-basis)
    complex-suspension-surjective

  integer-to-mod-two : GroupHom ℤGroup (ℤGroup/ 2)
  integer-to-mod-two = compGroupHom
    integer-to-pi4 (GroupEquiv→GroupHom presentation)

  integer-to-mod-two-surjective : isSurjective integer-to-mod-two
  integer-to-mod-two-surjective = compSurjective
    integer-to-pi4 (GroupEquiv→GroupHom presentation)
    integer-to-pi4-surjective (equivalence-is-surjective presentation)

  abstract
    suspension-is-quotient-reduction : (z : ℤ)
      → equivFun (fst presentation)
          (suspMapπ' 2 (equivFun (fst Uniform.uniform-basis) z))
        ≡ ℤ→Fin 1 z
    suspension-is-quotient-reduction =
      surjective-integer-mod-two-is-reduction
        integer-to-mod-two integer-to-mod-two-surjective

    uniform-suspended-hopf-is-one :
      equivFun (fst presentation) uniform-suspended-hopf-class ≡ 1
    uniform-suspended-hopf-is-one =
      sym (cong (λ x → equivFun (fst presentation) (suspMapπ' 2 x))
                 basis-one-is-actual-projection)
      ∙ suspension-is-quotient-reduction (pos 1)
      ∙ mod-two-reduction-one

    uniform-suspended-hopf-is-nonzero :
      ¬ (uniform-suspended-hopf-class ≡ GroupStr.1g (snd (π'Gr 3 (S₊∙ 3))))
    uniform-suspended-hopf-is-nonzero zero =
      mod-two-one-not-zero
        (sym uniform-suspended-hopf-is-one
         ∙ cong (equivFun (fst presentation)) zero
         ∙ IsGroupHom.pres1 (snd presentation))

    uniform-suspended-hopf-double-is-zero :
      GroupStr._·_ (snd (π'Gr 3 (S₊∙ 3)))
        uniform-suspended-hopf-class uniform-suspended-hopf-class
      ≡ GroupStr.1g (snd (π'Gr 3 (S₊∙ 3)))
    uniform-suspended-hopf-double-is-zero =
      equivalent-to-mod-two-double-is-zero presentation uniform-suspended-hopf-class

  uniform-suspended-hopf-has-order-two :
    (¬ (uniform-suspended-hopf-class ≡ GroupStr.1g (snd (π'Gr 3 (S₊∙ 3)))))
    × (GroupStr._·_ (snd (π'Gr 3 (S₊∙ 3)))
          uniform-suspended-hopf-class uniform-suspended-hopf-class
        ≡ GroupStr.1g (snd (π'Gr 3 (S₊∙ 3))))
  uniform-suspended-hopf-has-order-two =
    uniform-suspended-hopf-is-nonzero , uniform-suspended-hopf-double-is-zero

  suspension-is-reduction-under-reproduced-presentation : (z : ℤ)
    → equivFun (fst GroupSpecification.reproduced-pi4S3)
        (suspMapπ' 2 (equivFun (fst Uniform.uniform-basis) z))
      ≡ ℤ→Fin 1 z
  suspension-is-reduction-under-reproduced-presentation z =
    sym (cong (λ q → equivFun (fst q)
               (suspMapπ' 2 (equivFun (fst Uniform.uniform-basis) z)))
              presentation-agrees)
    ∙ suspension-is-quotient-reduction z

  -- Explicit statement using the original presentation, as requested.
  uniform-generator-under-reproduced-presentation :
    equivFun (fst GroupSpecification.reproduced-pi4S3)
      uniform-suspended-hopf-class ≡ 1
  uniform-generator-under-reproduced-presentation =
    sym (cong (λ q → equivFun (fst q) uniform-suspended-hopf-class)
              presentation-agrees)
    ∙ uniform-suspended-hopf-is-one
