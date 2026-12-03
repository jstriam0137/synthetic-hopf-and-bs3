{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorFreeContraction where

-- The coefficient-ring-linear free differential is the actual tensor
-- differential under the proved basis equivalence. Its scalar
-- augmentation and explicit contraction are therefore genuine, on
-- every element of the free total module.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.ExteriorOneResolution as One
import HopfInvariantOne.Algebra.ExteriorTensorResolution as Total
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.ExteriorTensorBasisComputation as Computation
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ContractionEquivalence as Transfer
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

conjugate : (n : ℕ) → AbGroupHom (D.At.Group n) (D.At.Group n)
conjugate n = compGroupHom (compGroupHom (B.decode n) (Total.differential n)) (B.encode n)

private
  base-differential-zero : (x : D.At.Group zero .fst)
    → D.differential zero .fst x ≡ AbGroupStr.0g (D.At.Group zero .snd)
  base-differential-zero = FM.Construction.hom-agreement
    (CommRing→Ring (B.Ring zero)) Unit (D.At.Free zero)
    (D.differential zero)
    (FM.Maps.zeroHom (CommRing→Ring (B.Ring zero)) (D.At.Free zero) (D.At.Free zero))
    (D.on-generator zero)

module Successor (n : ℕ)
  (previous : (x : D.At.Group n .fst) → conjugate n .fst x ≡ D.differential n .fst x) where
  private
    module F = D.At n
    module N = D.At (suc n)
    module G = AbGroupStr (N.Group .snd)
    module Old = Selection.Construction (B.Index n) (λ _ → B.Coefficient n)
    module New = Selection.Construction (B.Index (suc n)) (λ _ → B.Coefficient (suc n))
    module Step = D.Successor n
    module C = Computation.At n

    one : One.Coefficients.A .fst
    one = true , false
    u : One.Coefficients.A .fst
    u = false , true

  decode-differential : (x : F.Group .fst)
    → Total.differential n .fst (B.decode n .fst x)
      ≡ B.decode n .fst (D.differential n .fst x)
  decode-differential x = sym (B.decode-encode n (Total.differential n .fst (B.decode n .fst x)))
    ∙ cong (B.decode n .fst) (previous x)

  encode-constant : (k : ℕ) (x : F.Group .fst)
    → B.encode (suc n) .fst (One.Total.basis k .fst one ⊗ B.decode n .fst x)
      ≡ Step.include k .fst x
  encode-constant k = Old.hom-agreement N.Group
    (compGroupHom
      (compGroupHom (B.decode n)
        (rIncl⨂ {G = One.Total.Group} {H = Total.Group n} (One.Total.basis k .fst one)))
      (B.encode (suc n)))
    (Step.include k) (λ i r → C.encode-tensor-basis k i one r)

  encode-linear : (k : ℕ) (x : F.Group .fst)
    → B.encode (suc n) .fst (One.Total.basis k .fst u ⊗ B.decode n .fst x)
      ≡ Step.include-u k .fst x
  encode-linear k = Old.hom-agreement N.Group
    (compGroupHom
      (compGroupHom (B.decode n)
        (rIncl⨂ {G = One.Total.Group} {H = Total.Group n} (One.Total.basis k .fst u)))
      (B.encode (suc n)))
    (Step.include-u k) (λ i r → C.encode-tensor-basis k i u r)

  private
    killed-left : (a : One.Total.Group .fst) (x : F.Group .fst)
      → a ≡ AbGroupStr.0g (One.Total.Group .snd)
      → B.encode (suc n) .fst (a ⊗ B.decode n .fst x) ≡ G.0g
    killed-left a x killed = cong
      (λ z → B.encode (suc n) .fst (z ⊗ B.decode n .fst x)) killed
      ∙ cong (B.encode (suc n) .fst) (⊗AnnihilL {AGr = One.Total.Group} {BGr = Total.Group n} (B.decode n .fst x))
      ∙ IsGroupHom.pres1 (B.encode (suc n) .snd)

    u-closed : (k : ℕ)
      → One.Total.differential .fst (One.Total.basis k .fst u)
        ≡ AbGroupStr.0g (One.Total.Group .snd)
    u-closed zero = refl
    u-closed (suc k) = DS.base-neutral k

  constant-zero : (x : F.Group .fst)
    → B.encode (suc n) .fst (Total.differential (suc n) .fst
        (One.Total.basis zero .fst one ⊗ B.decode n .fst x))
      ≡ Step.include zero .fst (D.differential n .fst x)
  constant-zero x = IsGroupHom.pres· (B.encode (suc n) .snd)
      (One.Total.differential .fst (One.Total.basis zero .fst one) ⊗ B.decode n .fst x)
      (One.Total.basis zero .fst one ⊗ Total.differential n .fst (B.decode n .fst x))
    ∙ cong₂ G._+_
      (killed-left (One.Total.differential .fst (One.Total.basis zero .fst one)) x refl)
      (cong (λ z → B.encode (suc n) .fst (One.Total.basis zero .fst one ⊗ z)) (decode-differential x)
        ∙ encode-constant zero (D.differential n .fst x))
    ∙ G.+IdL _

  constant-successor : (k : ℕ) (x : F.Group .fst)
    → B.encode (suc n) .fst (Total.differential (suc n) .fst
        (One.Total.basis (suc k) .fst one ⊗ B.decode n .fst x))
      ≡ G._+_ (Step.include-u k .fst x)
        (Step.include (suc k) .fst (D.differential n .fst x))
  constant-successor k x = IsGroupHom.pres· (B.encode (suc n) .snd)
      (One.Total.differential .fst (One.Total.basis (suc k) .fst one) ⊗ B.decode n .fst x)
      (One.Total.basis (suc k) .fst one ⊗ Total.differential n .fst (B.decode n .fst x))
    ∙ cong₂ G._+_ (encode-linear k x)
      (cong (λ z → B.encode (suc n) .fst (One.Total.basis (suc k) .fst one ⊗ z)) (decode-differential x)
        ∙ encode-constant (suc k) (D.differential n .fst x))

  linear-closed : (k : ℕ) (x : F.Group .fst)
    → B.encode (suc n) .fst (Total.differential (suc n) .fst
        (One.Total.basis k .fst u ⊗ B.decode n .fst x))
      ≡ Step.include-u k .fst (D.differential n .fst x)
  linear-closed k x = IsGroupHom.pres· (B.encode (suc n) .snd)
      (One.Total.differential .fst (One.Total.basis k .fst u) ⊗ B.decode n .fst x)
      (One.Total.basis k .fst u ⊗ Total.differential n .fst (B.decode n .fst x))
    ∙ cong₂ G._+_
      (killed-left (One.Total.differential .fst (One.Total.basis k .fst u)) x (u-closed k))
      (cong (λ z → B.encode (suc n) .fst (One.Total.basis k .fst u ⊗ z)) (decode-differential x)
        ∙ encode-linear k (D.differential n .fst x))
    ∙ G.+IdL _

  private
    split-basis : (k : ℕ) (i : B.Index n) (r s : B.Coefficient n .fst)
      → conjugate (suc n) .fst (N.inclusion (k , i) .fst (r , s))
        ≡ G._+_
          (B.encode (suc n) .fst (Total.differential (suc n) .fst
            (One.Total.basis k .fst one ⊗ B.decode n .fst (F.inclusion i .fst r))))
          (B.encode (suc n) .fst (Total.differential (suc n) .fst
            (One.Total.basis k .fst u ⊗ B.decode n .fst (F.inclusion i .fst s))))
    split-basis k i r s = cong (λ x → B.encode (suc n) .fst (Total.differential (suc n) .fst x))
        (C.decode-basis k i r s)
      ∙ IsGroupHom.pres· (compGroupHom (Total.differential (suc n)) (B.encode (suc n)) .snd)
        (One.Total.basis k .fst one ⊗ B.decode n .fst (F.inclusion i .fst r))
        (One.Total.basis k .fst u ⊗ B.decode n .fst (F.inclusion i .fst s))

    basis-identity : (i : B.Index (suc n)) (r : B.Coefficient (suc n) .fst)
      → conjugate (suc n) .fst (N.inclusion i .fst r)
        ≡ D.differential (suc n) .fst (N.inclusion i .fst r)
    basis-identity (zero , i) (r , s) = split-basis zero i r s
      ∙ cong₂ G._+_ (constant-zero (F.inclusion i .fst r)) (linear-closed zero (F.inclusion i .fst s))
      ∙ sym (Step.basis-zero i r s)
    basis-identity (suc k , i) (r , s) = split-basis (suc k) i r s
      ∙ cong₂ G._+_ (constant-successor k (F.inclusion i .fst r))
        (linear-closed (suc k) (F.inclusion i .fst s))
      ∙ sym (G.+Assoc (Step.include-u k .fst (F.inclusion i .fst r))
        (Step.include (suc k) .fst (D.differential n .fst (F.inclusion i .fst r)))
        (Step.include-u (suc k) .fst (D.differential n .fst (F.inclusion i .fst s))))
      ∙ sym (Step.basis-successor k i r s)

  identity : (x : N.Group .fst) → conjugate (suc n) .fst x ≡ D.differential (suc n) .fst x
  identity = New.hom-agreement N.Group (conjugate (suc n)) (D.additive (suc n)) basis-identity

tensor-differential-identity : (n : ℕ) (x : D.At.Group n .fst)
  → conjugate n .fst x ≡ D.differential n .fst x
tensor-differential-identity zero x = IsGroupHom.pres1 (B.encode zero .snd) ∙ sym (base-differential-zero x)
tensor-differential-identity (suc n) = Successor.identity n (tensor-differential-identity n)

module At (n : ℕ) where
  private
    module G = AbGroupStr (D.At.Group n .snd)
    module T = Transfer.Construction (Total.Group n) (D.At.Group n) (B.equivalence n) (Total.complex n)
    module Aug = Transfer.Augmented (Total.Group n) (D.At.Group n) (B.equivalence n) (Total.augmented n)
    same = tensor-differential-identity n

  homotopy projection : AbGroupHom (D.At.Group n) (D.At.Group n)
  homotopy = T.homotopy
  projection = T.projection

  contracted : TC.Contracted (D.At.Group n)
  contracted .TC.Contracted.differential = D.additive n
  contracted .TC.Contracted.homotopy = homotopy
  contracted .TC.Contracted.projection = projection
  contracted .TC.Contracted.double-zero = T.double-zero
  contracted .TC.Contracted.differential-squared x = sym (same (D.differential n .fst x))
    ∙ cong (T.differential .fst) (sym (same x)) ∙ T.differential-squared x
  contracted .TC.Contracted.differential-projection x = sym (same (projection .fst x)) ∙ T.differential-projection x
  contracted .TC.Contracted.projection-differential x = cong (projection .fst) (sym (same x)) ∙ T.projection-differential x
  contracted .TC.Contracted.projection-squared = T.projection-squared
  contracted .TC.Contracted.contraction x = cong₂ G._+_ (sym (same (homotopy .fst x)))
    (cong (homotopy .fst) (sym (same x))) ∙ T.contraction x

  augmentation : AbGroupHom (D.At.Group n) AC.Scalars
  augmentation = Aug.augmentation
  unit : AbGroupHom AC.Scalars (D.At.Group n)
  unit = Aug.unit

  augmented : AC.Augmented (D.At.Group n)
  augmented .AC.Augmented.complex = contracted
  augmented .AC.Augmented.augmentation = augmentation
  augmented .AC.Augmented.unit = unit
  augmented .AC.Augmented.augmentation-unit = Aug.augmentation-unit
  augmented .AC.Augmented.projection-is-augmentation = AC.Augmented.projection-is-augmentation Aug.augmented

  cycle-primitive : (x : D.At.Group n .fst)
    → D.differential n .fst x ≡ G.0g → augmentation .fst x ≡ false
    → D.differential n .fst (homotopy .fst x) ≡ x
  cycle-primitive = AC.Exactness.cycle-primitive (D.At.Group n) augmented
