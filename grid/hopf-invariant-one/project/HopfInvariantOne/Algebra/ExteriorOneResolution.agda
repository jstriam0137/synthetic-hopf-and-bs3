{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ExteriorOneResolution where

-- The actual one-generator exterior algebra is the dual-number ring
-- over BoolCR. Multiplication by its square-zero generator gives the
-- repeated free rank-one resolution. All coefficient and total-complex
-- contractions are explicit, with no selected preimages or exactness
-- assumptions. The total object is the genuine direct sum over ℕ.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.PolynomialDerivation as PD
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.TensorContraction as TC

module Coefficients where
  private
    module Dual = PD.Dual BoolCR
    module B = CommRingStr (BoolCR .snd)
    module BT = RingTheory (CommRing→Ring BoolCR)

  E : CommRing ℓ-zero
  E = Dual.ring

  A : AbGroup ℓ-zero
  A = CommRing→AbGroup E

  Scalars : AbGroup ℓ-zero
  Scalars = CommRing→AbGroup BoolCR

  private module R = CommRingStr (E .snd)

  u : E .fst
  u = false , true

  u-squared : R._·_ u u ≡ R.0r
  u-squared = refl

  differential : AbGroupHom A A
  differential .fst x = false , x .fst
  differential .snd = makeIsGroupHom (λ x y → refl)

  homotopy : AbGroupHom A A
  homotopy .fst x = x .snd , false
  homotopy .snd = makeIsGroupHom (λ x y → refl)

  augmentation : AbGroupHom A Scalars
  augmentation = Dual.projection .fst , makeIsGroupHom (IsCommRingHom.pres+ (Dual.projection .snd))

  unit : AbGroupHom Scalars A
  unit = Dual.constant .fst , makeIsGroupHom (IsCommRingHom.pres+ (Dual.constant .snd))

  projection : AbGroupHom A A
  projection = compGroupHom augmentation unit

  differential-is-u : (x : E .fst) → R._·_ u x ≡ differential .fst x
  differential-is-u x = ΣPathP
    (BT.0LeftAnnihilates (x .fst) ,
     cong₂ B._+_ (B.·IdL (x .fst)) (BT.0LeftAnnihilates (x .snd)) ∙ B.+IdR (x .fst))

  differential-linear : (r x : E .fst)
    → differential .fst (R._·_ r x) ≡ R._·_ r (differential .fst x)
  differential-linear r x = sym (differential-is-u (R._·_ r x))
    ∙ R.·Assoc u r x ∙ cong (R._· x) (R.·Comm u r)
    ∙ sym (R.·Assoc r u x) ∙ cong (R._·_ r) (differential-is-u x)

  differential-squared : (x : A .fst)
    → differential .fst (differential .fst x) ≡ R.0r
  differential-squared x = refl

  augmentation-differential : (x : A .fst)
    → augmentation .fst (differential .fst x) ≡ false
  augmentation-differential x = refl

  augmentation-unit : (b : Bool) → augmentation .fst (unit .fst b) ≡ b
  augmentation-unit b = refl

  double-zero : (x : A .fst) → R._+_ x x ≡ R.0r
  double-zero = CF.CharacteristicTwo.double-zero E refl

  positive-contraction : (x : A .fst)
    → R._+_ (differential .fst (homotopy .fst x)) (homotopy .fst (differential .fst x)) ≡ x
  positive-contraction x = ΣPathP (B.+IdL (x .fst) , B.+IdR (x .snd))

  zero-contraction : (x : A .fst)
    → differential .fst (homotopy .fst x) ≡ R._+_ x (projection .fst x)
  zero-contraction x = sym (ΣPathP
    (CF.CharacteristicTwo.double-zero BoolCR refl (x .fst) , B.+IdR (x .snd)))

  positive-exact : (x : A .fst) → differential .fst x ≡ R.0r
    → differential .fst (homotopy .fst x) ≡ x
  positive-exact x closed = sym (R.+IdR _)
    ∙ cong (R._+_ (differential .fst (homotopy .fst x)))
        (sym (cong (homotopy .fst) closed ∙ IsGroupHom.pres1 (homotopy .snd)))
    ∙ positive-contraction x

  augmentation-exact : (x : A .fst) → augmentation .fst x ≡ false
    → differential .fst (homotopy .fst x) ≡ x
  augmentation-exact x augmented = zero-contraction x
    ∙ cong (R._+_ x) (cong (unit .fst) augmented ∙ IsGroupHom.pres1 (unit .snd))
    ∙ R.+IdR x

module Total where
  private
    module C = Coefficients
    module S = Selection.Construction ℕ (λ _ → C.A)
    module A = AbGroupStr (C.A .snd)

  Group : AbGroup ℓ-zero
  Group = S.Total
  private module G = AbGroupStr (Group .snd)

  basis : (n : ℕ) → AbGroupHom C.A Group
  basis = S.basis

  private
    differential-component : (n : ℕ) → AbGroupHom C.A Group
    differential-component zero = trivGroupHom
    differential-component (suc n) = compGroupHom C.differential (basis n)

    homotopy-component : (n : ℕ) → AbGroupHom C.A Group
    homotopy-component n = compGroupHom C.homotopy (basis (suc n))

    projection-component : (n : ℕ) → AbGroupHom C.A Group
    projection-component zero = compGroupHom C.projection (basis zero)
    projection-component (suc n) = trivGroupHom

    augmentation-component : (n : ℕ) → AbGroupHom C.A C.Scalars
    augmentation-component zero = C.augmentation
    augmentation-component (suc n) = trivGroupHom

  differential : AbGroupHom Group Group
  differential = UP.⊕HIT→H-hom ℕ (λ _ → C.A .fst) (λ _ → C.A .snd) Group differential-component

  homotopy : AbGroupHom Group Group
  homotopy = UP.⊕HIT→H-hom ℕ (λ _ → C.A .fst) (λ _ → C.A .snd) Group homotopy-component

  projection : AbGroupHom Group Group
  projection = UP.⊕HIT→H-hom ℕ (λ _ → C.A .fst) (λ _ → C.A .snd) Group projection-component

  augmentation : AbGroupHom Group C.Scalars
  augmentation = UP.⊕HIT→H-hom ℕ (λ _ → C.A .fst) (λ _ → C.A .snd) C.Scalars augmentation-component

  unit : AbGroupHom C.Scalars Group
  unit = compGroupHom C.unit (basis 0)

  private
    d = differential .fst
    h = homotopy .fst
    p = projection .fst

  double-zero : (x : Group .fst) → G._+_ x x ≡ G.0g
  double-zero = S.hom-agreement Group (addGroupHom Group Group idGroupHom idGroupHom) trivGroupHom
    (λ n x → DS.base-add n x x ∙ cong (basis n .fst) (C.double-zero x) ∙ DS.base-neutral n)

  differential-squared : (x : Group .fst) → d (d x) ≡ G.0g
  differential-squared = S.hom-agreement Group (compGroupHom differential differential) trivGroupHom on-basis
    where
    on-basis : (n : ℕ) (x : C.A .fst) → d (d (basis n .fst x)) ≡ G.0g
    on-basis zero x = IsGroupHom.pres1 (differential .snd)
    on-basis (suc zero) x = refl
    on-basis (suc (suc n)) x = cong (basis n .fst) (C.differential-squared x) ∙ DS.base-neutral n

  differential-projection : (x : Group .fst) → d (p x) ≡ G.0g
  differential-projection = S.hom-agreement Group (compGroupHom projection differential) trivGroupHom
    (λ { zero x → refl ; (suc n) x → IsGroupHom.pres1 (differential .snd) })

  projection-differential : (x : Group .fst) → p (d x) ≡ G.0g
  projection-differential = S.hom-agreement Group (compGroupHom differential projection) trivGroupHom
    (λ { zero x → IsGroupHom.pres1 (projection .snd)
       ; (suc zero) x → DS.base-neutral zero
       ; (suc (suc n)) x → refl })

  projection-squared : (x : Group .fst) → p (p x) ≡ p x
  projection-squared = S.hom-agreement Group (compGroupHom projection projection) projection
    (λ { zero x → refl ; (suc n) x → IsGroupHom.pres1 (projection .snd) })

  contraction : (x : Group .fst) → G._+_ (d (h x)) (h (d x)) ≡ G._+_ x (p x)
  contraction = S.hom-agreement Group
    (addGroupHom Group Group (compGroupHom homotopy differential) (compGroupHom differential homotopy))
    (addGroupHom Group Group idGroupHom projection) on-basis
    where
    on-basis : (n : ℕ) (x : C.A .fst)
      → G._+_ (d (h (basis n .fst x))) (h (d (basis n .fst x)))
        ≡ G._+_ (basis n .fst x) (p (basis n .fst x))
    on-basis zero x = G.+IdR (basis 0 .fst (C.differential .fst (C.homotopy .fst x)))
      ∙ cong (basis 0 .fst) (C.zero-contraction x)
      ∙ sym (DS.base-add zero x (C.projection .fst x))
    on-basis (suc n) x = DS.base-add (suc n)
        (C.differential .fst (C.homotopy .fst x)) (C.homotopy .fst (C.differential .fst x))
      ∙ cong (basis (suc n) .fst) (C.positive-contraction x)
      ∙ sym (G.+IdR (basis (suc n) .fst x))

  projection-is-augmentation : (x : Group .fst)
    → p x ≡ unit .fst (augmentation .fst x)
  projection-is-augmentation = S.hom-agreement Group projection (compGroupHom augmentation unit)
    (λ { zero x → refl ; (suc n) x → sym (IsGroupHom.pres1 (unit .snd)) })

  augmentation-unit : (b : Bool) → augmentation .fst (unit .fst b) ≡ b
  augmentation-unit b = refl

  contracted : TC.Contracted Group
  contracted .TC.Contracted.differential = differential
  contracted .TC.Contracted.homotopy = homotopy
  contracted .TC.Contracted.projection = projection
  contracted .TC.Contracted.double-zero = double-zero
  contracted .TC.Contracted.differential-squared = differential-squared
  contracted .TC.Contracted.differential-projection = differential-projection
  contracted .TC.Contracted.projection-differential = projection-differential
  contracted .TC.Contracted.projection-squared = projection-squared
  contracted .TC.Contracted.contraction = contraction

  augmented-exact : (x : Group .fst) → d x ≡ G.0g → augmentation .fst x ≡ false
    → d (h x) ≡ x
  augmented-exact x closed augmented = TC.Exactness.primitive-for-cycle Group contracted x closed
    (projection-is-augmentation x ∙ cong (unit .fst) augmented ∙ IsGroupHom.pres1 (unit .snd))
