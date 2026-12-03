{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ContractionEquivalence where

-- Actual contractions and scalar augmentations transport along an
-- actual additive equivalence. The resulting operators are explicit
-- conjugates, and every contraction identity is proved from its maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

module Construction {ℓ ℓ′} (A : AbGroup ℓ) (B : AbGroup ℓ′)
  (e : AbGroupEquiv A B) (C : TC.Contracted A) where
  private
    module AS = AbGroupStr (A .snd)
    module BS = AbGroupStr (B .snd)
    module CS = TC.Contracted C

  forward : AbGroupHom A B
  forward = GroupEquiv→GroupHom e
  backward : AbGroupHom B A
  backward = GroupEquiv→GroupHom (invGroupEquiv e)

  conjugate : AbGroupHom A A → AbGroupHom B B
  conjugate h = compGroupHom (compGroupHom backward h) forward

  private
    f = forward .fst
    g = backward .fst
    sec = secEq (e .fst)
    ret = retEq (e .fst)

  double-zero : (x : B .fst) → BS._+_ x x ≡ BS.0g
  double-zero x = cong₂ BS._+_ (sym (sec x)) (sym (sec x))
    ∙ sym (IsGroupHom.pres· (forward .snd) (g x) (g x))
    ∙ cong f (CS.double-zero (g x)) ∙ IsGroupHom.pres1 (forward .snd)

  private
    conjugate-compose : (h k : AbGroupHom A A) (x : B .fst)
      → conjugate h .fst (conjugate k .fst x)
        ≡ f (h .fst (k .fst (g x)))
    conjugate-compose h k x = cong (λ y → f (h .fst y)) (ret (k .fst (g x)))

    composite-zero : (h k : AbGroupHom A A)
      → ((a : A .fst) → h .fst (k .fst a) ≡ AS.0g)
      → (x : B .fst) → conjugate h .fst (conjugate k .fst x) ≡ BS.0g
    composite-zero h k vanishes x = conjugate-compose h k x
      ∙ cong f (vanishes (g x)) ∙ IsGroupHom.pres1 (forward .snd)

  differential homotopy projection : AbGroupHom B B
  differential = conjugate CS.differential
  homotopy = conjugate CS.homotopy
  projection = conjugate CS.projection

  differential-squared : (x : B .fst) → differential .fst (differential .fst x) ≡ BS.0g
  differential-squared = composite-zero CS.differential CS.differential CS.differential-squared

  differential-projection : (x : B .fst) → differential .fst (projection .fst x) ≡ BS.0g
  differential-projection = composite-zero CS.differential CS.projection CS.differential-projection

  projection-differential : (x : B .fst) → projection .fst (differential .fst x) ≡ BS.0g
  projection-differential = composite-zero CS.projection CS.differential CS.projection-differential

  projection-squared : (x : B .fst) → projection .fst (projection .fst x) ≡ projection .fst x
  projection-squared x = conjugate-compose CS.projection CS.projection x
    ∙ cong f (CS.projection-squared (g x))

  contraction : (x : B .fst)
    → BS._+_ (differential .fst (homotopy .fst x)) (homotopy .fst (differential .fst x))
      ≡ BS._+_ x (projection .fst x)
  contraction x = cong₂ BS._+_
      (conjugate-compose CS.differential CS.homotopy x)
      (conjugate-compose CS.homotopy CS.differential x)
    ∙ sym (IsGroupHom.pres· (forward .snd)
      (CS.differential .fst (CS.homotopy .fst (g x)))
      (CS.homotopy .fst (CS.differential .fst (g x))))
    ∙ cong f (CS.contraction (g x))
    ∙ IsGroupHom.pres· (forward .snd) (g x) (CS.projection .fst (g x))
    ∙ cong (BS._+ projection .fst x) (sec x)

  contracted : TC.Contracted B
  contracted .TC.Contracted.differential = differential
  contracted .TC.Contracted.homotopy = homotopy
  contracted .TC.Contracted.projection = projection
  contracted .TC.Contracted.double-zero = double-zero
  contracted .TC.Contracted.differential-squared = differential-squared
  contracted .TC.Contracted.differential-projection = differential-projection
  contracted .TC.Contracted.projection-differential = projection-differential
  contracted .TC.Contracted.projection-squared = projection-squared
  contracted .TC.Contracted.contraction = contraction

module Augmented {ℓ ℓ′} (A : AbGroup ℓ) (B : AbGroup ℓ′)
  (e : AbGroupEquiv A B) (C : AC.Augmented A) where
  private
    module CS = AC.Augmented C
    module T = Construction A B e CS.complex

  augmentation : AbGroupHom B AC.Scalars
  augmentation = compGroupHom T.backward CS.augmentation

  unit : AbGroupHom AC.Scalars B
  unit = compGroupHom CS.unit T.forward

  augmentation-unit : (b : Bool) → augmentation .fst (unit .fst b) ≡ b
  augmentation-unit b = cong (CS.augmentation .fst) (retEq (e .fst) (CS.unit .fst b))
    ∙ CS.augmentation-unit b

  augmented : AC.Augmented B
  augmented .AC.Augmented.complex = T.contracted
  augmented .AC.Augmented.augmentation = augmentation
  augmented .AC.Augmented.unit = unit
  augmented .AC.Augmented.augmentation-unit = augmentation-unit
  augmented .AC.Augmented.projection-is-augmentation x =
    cong (T.forward .fst) (CS.projection-is-augmentation (T.backward .fst x))
