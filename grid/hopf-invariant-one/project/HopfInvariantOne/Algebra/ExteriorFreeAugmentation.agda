{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorFreeAugmentation where

-- The transported tensor augmentation is linear for the actual scalar
-- augmentation of the finite exterior ring. Its exact coefficient
-- formula proves positive-degree vanishing and gives an explicit
-- degree-zero section in the literal free homogeneous term.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PolynomialDerivation as PD
import HopfInvariantOne.Algebra.FreeRankOne as RankOne
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.FreeDegreeSlices as Slice
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorFreeContraction as C
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

private
  module BS = CommRingStr (BoolCR .snd)
  module BT = RingTheory (CommRing→Ring BoolCR)

ring-augmentation : (n : ℕ) → CommRingHom (B.Ring n) BoolCR
ring-augmentation zero = idCommRingHom BoolCR
ring-augmentation (suc n) = ring-augmentation n ∘cr PD.Dual.projection (B.Ring n)

ring-unit : (n : ℕ) → CommRingHom BoolCR (B.Ring n)
ring-unit zero = idCommRingHom BoolCR
ring-unit (suc n) = PD.Dual.constant (B.Ring n) ∘cr ring-unit n

ring-section : (n : ℕ) (b : Bool) → ring-augmentation n .fst (ring-unit n .fst b) ≡ b
ring-section zero b = refl
ring-section (suc n) b = ring-section n b

Trivial : (n : ℕ) → LeftModule (CommRing→Ring (B.Ring n)) ℓ-zero
Trivial n = RankOne.Restriction.moduleS (CommRing→Ring (B.Ring n)) (CommRing→Ring BoolCR)
  (CommRingHom→RingHom (ring-augmentation n))

coefficient : (n : ℕ) (i : B.Index n) → AbGroupHom (B.Coefficient n) AC.Scalars
coefficient zero i = idGroupHom
coefficient (suc n) (zero , i) = compGroupHom
  (fst , makeIsGroupHom (λ _ _ → refl)) (coefficient n i)
coefficient (suc n) (suc k , i) = trivGroupHom

coefficient-linear : (n : ℕ) (i : B.Index n) (r a : B.Coefficient n .fst)
  → coefficient n i .fst (CommRingStr._·_ (B.Ring n .snd) r a)
    ≡ BS._·_ (ring-augmentation n .fst r) (coefficient n i .fst a)
coefficient-linear zero i r a = refl
coefficient-linear (suc n) (zero , i) r a = coefficient-linear n i (r .fst) (a .fst)
coefficient-linear (suc n) (suc k , i) r a = sym (BT.0RightAnnihilates (ring-augmentation n .fst (r .fst)))

augmentation-basis : (n : ℕ) (i : B.Index n) (r : B.Coefficient n .fst)
  → C.At.augmentation n .fst (D.At.inclusion n i .fst r) ≡ coefficient n i .fst r
augmentation-basis zero tt r = refl
augmentation-basis (suc n) (zero , i) (r , s) =
  BS.+IdR (C.At.augmentation n .fst (D.At.inclusion n i .fst r)) ∙ augmentation-basis n i r
augmentation-basis (suc n) (suc k , i) (r , s) = refl

zero-index : (n : ℕ) → B.Index n
zero-index zero = tt
zero-index (suc n) = zero , zero-index n

zero-index-degree : (n : ℕ) → B.degree n (zero-index n) ≡ zero
zero-index-degree zero = refl
zero-index-degree (suc n) = zero-index-degree n

zero-index-coefficient : (n : ℕ) (r : B.Coefficient n .fst)
  → coefficient n (zero-index n) .fst r ≡ ring-augmentation n .fst r
zero-index-coefficient zero r = refl
zero-index-coefficient (suc n) r = zero-index-coefficient n (r .fst)

positive-coefficient : (n : ℕ) (i : B.Index n) → ¬ B.degree n i ≡ zero
  → (r : B.Coefficient n .fst) → coefficient n i .fst r ≡ false
positive-coefficient zero i positive r = Empty.rec (positive refl)
positive-coefficient (suc n) (zero , i) positive r = positive-coefficient n i positive (r .fst)
positive-coefficient (suc n) (suc k , i) positive r = refl

module At (n : ℕ) where
  private
    R = CommRing→Ring (B.Ring n)
    module All = D.At n
    module S = Selection.Construction (B.Index n) (λ _ → B.Coefficient n)
    module Grades = Slice.Construction R (B.Index n) (B.degree n)

  scalar-compatible : (r : B.Coefficient n .fst) (x : All.Free .fst)
    → C.At.augmentation n .fst (All.scalar r .fst x)
      ≡ BS._·_ (ring-augmentation n .fst r) (C.At.augmentation n .fst x)
  scalar-compatible r = S.hom-agreement AC.Scalars
    (compGroupHom (All.scalar r) (C.At.augmentation n))
    ((λ x → BS._·_ (ring-augmentation n .fst r) (C.At.augmentation n .fst x)) , makeIsGroupHom
      (λ x y → cong (BS._·_ (ring-augmentation n .fst r))
          (IsGroupHom.pres· (C.At.augmentation n .snd) x y)
        ∙ BS.·DistR+ (ring-augmentation n .fst r) (C.At.augmentation n .fst x) (C.At.augmentation n .fst y)))
    (λ i a → augmentation-basis n i (CommRingStr._·_ (B.Ring n .snd) r a)
      ∙ coefficient-linear n i r a
      ∙ cong (BS._·_ (ring-augmentation n .fst r)) (sym (augmentation-basis n i a)))

  augmentation : LeftModuleHom All.Free (Trivial n)
  augmentation = FM.Maps.fromAdditive R (C.At.augmentation n) scalar-compatible

  augmentation-differential : (x : All.Free .fst)
    → augmentation .fst (D.differential n .fst x) ≡ false
  augmentation-differential x = sym (AC.Augmented.augmentation-unit (C.At.augmented n)
      (augmentation .fst (D.differential n .fst x)))
    ∙ cong (augmentation .fst)
      (sym (AC.Augmented.projection-is-augmentation (C.At.augmented n) (D.differential n .fst x)))
    ∙ cong (augmentation .fst)
      (TC.Contracted.projection-differential (C.At.contracted n) x)
    ∙ IsGroupHom.pres1 (C.At.augmentation n .snd)

  positive-augmentation : (q : ℕ) (x : Grades.At.Free (suc q) .fst)
    → augmentation .fst (Grades.At.include (suc q) .fst x) ≡ false
  positive-augmentation q = FM.Construction.hom-agreement R (Grades.At.Index (suc q)) (Trivial n)
    (compLeftModuleHom (Grades.At.include-linear (suc q)) augmentation)
    (FM.Maps.zeroHom R (Grades.At.Free (suc q)) (Trivial n))
    (λ i → augmentation-basis n (i .fst) (CommRingStr.1r (B.Ring n .snd))
      ∙ positive-coefficient n (i .fst) (λ p → snotz (sym (i .snd) ∙ p)) (CommRingStr.1r (B.Ring n .snd)))

  initial-section : Bool → Grades.At.Free zero .fst
  initial-section b = Grades.At.inclusion zero (zero-index n , zero-index-degree n) .fst (ring-unit n .fst b)

  initial-section-law : (b : Bool)
    → augmentation .fst (Grades.At.include zero .fst (initial-section b)) ≡ b
  initial-section-law b = augmentation-basis n (zero-index n) (ring-unit n .fst b)
    ∙ zero-index-coefficient n (ring-unit n .fst b) ∙ ring-section n b
