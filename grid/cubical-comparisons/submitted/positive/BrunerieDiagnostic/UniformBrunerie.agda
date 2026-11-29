{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BrunerieDiagnostic.UniformBrunerie where

-- The reference integer is recomputed in our Normalize client.  What is new here
-- is transfer to the coordinate equivalence induced by the ORIGINAL
-- uniform complex Hopf consumer, via its actual projection and LES.
-- This is a proof of the absolute value in that coordinate system; it
-- is not a claim that the uniform integer itself normalizes by refl.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int using (ℤ; abs; negsuc)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Whitehead using ([_∣_])
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import Cubical.Homotopy.Group.Pi4S3.DirectProof as Direct
import Cubical.Homotopy.Group.Pi4S3.BrunerieNumber as Brunerie
import BrunerieDiagnostic.Coordinates as Coordinates
import BrunerieDiagnostic.UniformCircle as UniformCircle
import BrunerieDiagnostic.Normalize as Compute

whitehead-square : π' 3 (S₊∙ 2)
whitehead-square = ∣ [ idfun∙ (S₊∙ 2) ∣ idfun∙ (S₊∙ 2) ] ∣₂

reference-element-is-square : Direct.η ≡ whitehead-square
reference-element-is-square = Brunerie.fold∘W≡Whitehead

module Integral = Coordinates.IntegralCoordinates (π'Gr 2 (S₊∙ 2))

-- Retain the upstream transport lemmas that connect the actual Whitehead
-- element to the simplified representative that was evaluated by refl.
reference-to-join : GroupEquiv (π'Gr 2 (S₊∙ 2)) Direct.π₃*S³
reference-to-join = compGroupEquiv
  (compGroupEquiv Direct.π₃S²≅π₃*S²-abs Direct.π₃*S²≅π₃*joinS¹S¹-abs)
  Direct.π₃*joinS¹S¹≅π₃*S³-abs

reference-to-join-element : equivFun (fst reference-to-join) Direct.η ≡ Direct.η₃
reference-to-join-element =
  cong (equivFun (fst Direct.π₃*joinS¹S¹≅π₃*S³-abs))
    (cong (equivFun (fst Direct.π₃*S²≅π₃*joinS¹S¹-abs)) Direct.η↦η₁-abs
      ∙ Direct.η₁↦η₂-abs)
  ∙ Direct.η₂↦η₃-abs

-- Crucial computation boundary: finish ALL geometric transports before
-- applying the integer computer.  Otherwise type checking an intermediate
-- path can try to evaluate the computer on the original, large η₃ term.
-- A map and its element-comparison proof travel together in each package.
module GeometricTransport where
  abstract
    to-computer-data :
      Σ[ comparison ∈ GroupEquiv (π'Gr 2 (S₊∙ 2)) Direct.π₃*S³' ]
        (equivFun (fst comparison) Direct.η ≡ Direct.η₃')
    to-computer-data =
      compGroupEquiv reference-to-join Direct.π₃*S³≅π₃*S³'
      , (cong (equivFun (fst Direct.π₃*S³≅π₃*S³'))
          reference-to-join-element
         ∙ Direct.π₃*S³≅π₃*S³'-pres-η₃)

module ComputedReference where
  abstract
    coordinate-data :
      Σ[ comparison ∈ GroupEquiv (π'Gr 2 (S₊∙ 2)) ℤGroup ]
        (equivFun (fst comparison) Direct.η ≡ Compute.computedBrunerie)
    coordinate-data =
      compGroupEquiv (fst GeometricTransport.to-computer-data) Direct.computerIso
      , (cong (fst Direct.computer) (snd GeometricTransport.to-computer-data)
          ∙ sym Compute.computation-agreement)

reference-equivalence : GroupEquiv (π'Gr 2 (S₊∙ 2)) ℤGroup
reference-equivalence = fst ComputedReference.coordinate-data

reference-element-computation :
  equivFun (fst reference-equivalence) Direct.η ≡ Compute.computedBrunerie
reference-element-computation = snd ComputedReference.coordinate-data

reference-basis : GroupEquiv ℤGroup (π'Gr 2 (S₊∙ 2))
reference-basis = invGroupEquiv reference-equivalence

reference-coordinate : Integral.coordinate reference-basis Direct.η ≡ negsuc 1
reference-coordinate = reference-element-computation ∙ Compute.normalization

reference-square-absolute :
  Integral.absolute-coordinate reference-basis whitehead-square ≡ 2
reference-square-absolute =
  sym (cong (Integral.absolute-coordinate reference-basis)
            reference-element-is-square)
  ∙ cong abs reference-coordinate

module Construction (e : S¹) (raw : S¹ → S¹ → S¹)
  (leftAtUnit : isEquiv (raw e))
  (rightAtUnit : isEquiv (λ x → raw x e)) where

  module Uniform = UniformCircle.Construction
    e raw leftAtUnit rightAtUnit

  uniform-Brunerie-integer : ℤ
  uniform-Brunerie-integer = Uniform.uniform-coordinate whitehead-square

  uniform-Brunerie-number : ℕ
  uniform-Brunerie-number = abs uniform-Brunerie-integer

  uniform-Brunerie-number-is-two : uniform-Brunerie-number ≡ 2
  uniform-Brunerie-number-is-two =
    Uniform.absolute-coordinate-transfer reference-basis whitehead-square 2
      reference-square-absolute
