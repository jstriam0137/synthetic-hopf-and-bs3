{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AugmentedTensorContraction where

-- Tensoring two explicitly contracted augmented complexes over F₂
-- preserves the actual scalar augmentation and its section. Together
-- with TensorContraction, this constructs a primitive for every cycle
-- in the augmentation kernel, without a finite-dimensional choice.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.TensorContraction as TC

Scalars : AbGroup ℓ-zero
Scalars = CommRing→AbGroup BoolCR

record Augmented {ℓ} (A : AbGroup ℓ) : Type ℓ where
  field
    complex : TC.Contracted A
    augmentation : AbGroupHom A Scalars
    unit : AbGroupHom Scalars A
    augmentation-unit : (b : Bool) → augmentation .fst (unit .fst b) ≡ b
    projection-is-augmentation : (x : A .fst)
      → TC.Contracted.projection complex .fst x ≡ unit .fst (augmentation .fst x)

module Exactness {ℓ} (A : AbGroup ℓ) (C : Augmented A) where
  open Augmented C
  open TC.Contracted complex using (differential; homotopy)
  private module G = AbGroupStr (A .snd)

  cycle-primitive : (x : A .fst) → differential .fst x ≡ G.0g → augmentation .fst x ≡ false
    → differential .fst (homotopy .fst x) ≡ x
  cycle-primitive x closed augmented = TC.Exactness.primitive-for-cycle A complex x closed
    (projection-is-augmentation x ∙ cong (unit .fst) augmented ∙ IsGroupHom.pres1 (unit .snd))

module Tensor {ℓ ℓ′} (A : AbGroup ℓ) (B : AbGroup ℓ′)
  (CA : Augmented A) (CB : Augmented B) where
  private
    module AC = Augmented CA
    module BC = Augmented CB
    module C = TC.Tensor A B AC.complex BC.complex
    module BG = CommRingStr (BoolCR .snd)

  T : AbGroup (ℓ-max ℓ ℓ′)
  T = A ⨂ B

  complex : TC.Contracted T
  complex = C.contracted

  private
    _⊗AB_ : A .fst → B .fst → T .fst
    _⊗AB_ = _⊗_ {AGr = A} {BGr = B}

    scalarProduct : AbGroupHom (Scalars ⨂ Scalars) Scalars
    scalarProduct = TensorMultHom {G' = CommRing→Ring BoolCR}

  augmentation : AbGroupHom T Scalars
  augmentation = compGroupHom (inducedHom⨂ AC.augmentation BC.augmentation) scalarProduct

  unit : AbGroupHom Scalars T
  unit = compGroupHom AC.unit (lIncl⨂ {G = A} {H = B} (BC.unit .fst true))

  augmentation-unit : (b : Bool) → augmentation .fst (unit .fst b) ≡ b
  augmentation-unit b = cong₂ BG._·_ (AC.augmentation-unit b) (BC.augmentation-unit true)
    ∙ BG.·IdR b

  private
    scalars-slide : (a b : Bool)
      → AC.unit .fst a ⊗AB BC.unit .fst b
        ≡ AC.unit .fst (BG._·_ a b) ⊗AB BC.unit .fst true
    scalars-slide true true = refl
    scalars-slide false true = refl
    scalars-slide a false = cong (λ z → AC.unit .fst a ⊗AB z) (IsGroupHom.pres1 (BC.unit .snd))
      ∙ ⊗AnnihilR {AGr = A} {BGr = B} (AC.unit .fst a)
      ∙ sym (cong (λ z → z ⊗AB BC.unit .fst true)
          (cong (AC.unit .fst) (zeroProduct a) ∙ IsGroupHom.pres1 (AC.unit .snd))
        ∙ ⊗AnnihilL {AGr = A} {BGr = B} (BC.unit .fst true))
      where
      zeroProduct : (a : Bool) → BG._·_ a false ≡ false
      zeroProduct false = refl
      zeroProduct true = refl

  projection-is-augmentation : (x : T .fst)
    → TC.Contracted.projection complex .fst x ≡ unit .fst (augmentation .fst x)
  projection-is-augmentation = C.hom-agreement T C.projection (compGroupHom augmentation unit)
    (λ a b → cong₂ _⊗AB_ (AC.projection-is-augmentation a) (BC.projection-is-augmentation b)
      ∙ scalars-slide (AC.augmentation .fst a) (BC.augmentation .fst b))

  augmented : Augmented T
  augmented .Augmented.complex = complex
  augmented .Augmented.augmentation = augmentation
  augmented .Augmented.unit = unit
  augmented .Augmented.augmentation-unit = augmentation-unit
  augmented .Augmented.projection-is-augmentation = projection-is-augmentation

scalar-complex : TC.Contracted Scalars
scalar-complex .TC.Contracted.differential = trivGroupHom
scalar-complex .TC.Contracted.homotopy = trivGroupHom
scalar-complex .TC.Contracted.projection = idGroupHom
scalar-complex .TC.Contracted.double-zero = CF.CharacteristicTwo.double-zero BoolCR refl
scalar-complex .TC.Contracted.differential-squared x = refl
scalar-complex .TC.Contracted.differential-projection x = refl
scalar-complex .TC.Contracted.projection-differential x = refl
scalar-complex .TC.Contracted.projection-squared x = refl
scalar-complex .TC.Contracted.contraction x = sym (CF.CharacteristicTwo.double-zero BoolCR refl x)

scalar-augmented : Augmented Scalars
scalar-augmented .Augmented.complex = scalar-complex
scalar-augmented .Augmented.augmentation = idGroupHom
scalar-augmented .Augmented.unit = idGroupHom
scalar-augmented .Augmented.augmentation-unit b = refl
scalar-augmented .Augmented.projection-is-augmentation x = refl
