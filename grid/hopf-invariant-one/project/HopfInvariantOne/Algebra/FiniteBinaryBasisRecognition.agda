{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteBinaryBasisRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as D

module At (I : Type₀) (fin : isFinSet I) (H : AbGroup ℓ-zero) where
  module C = D.Canonical I (isFinSet→Discrete fin) Scalars
  module From (f : AbGroupHom C.S.Total H) (chart : AbGroupEquiv H C.Coordinates)
    (hit : ∀ i → chart .fst .fst (f .fst (C.S.basis i .fst true)) i ≡ true)
    (miss : ∀ i j → ¬ (i ≡ j) → chart .fst .fst (f .fst (C.S.basis i .fst true)) j ≡ false) where
    private
      left = compGroupHom f (GroupEquiv→GroupHom chart)
      at-true : ∀ i j → left .fst (C.S.basis i .fst true) j ≡ C.forward .fst (C.S.basis i .fst true) j
      at-true i j = go (isFinSet→Discrete fin i j)
        where
        go : Dec (i ≡ j) → left .fst (C.S.basis i .fst true) j ≡ C.forward .fst (C.S.basis i .fst true) j
        go (no ne) = miss i j ne ∙ sym (C.basis-off-diagonal i j ne true)
        go (yes e) = subst (λ z → left .fst (C.S.basis i .fst true) z ≡ C.forward .fst (C.S.basis i .fst true) z) e (hit i ∙ sym (C.basis-diagonal i true))
      at : ∀ i b → left .fst (C.S.basis i .fst b) ≡ C.forward .fst (C.S.basis i .fst b)
      at i true = funExt (at-true i)
      at i false = IsGroupHom.pres1 (compGroupHom (C.S.basis i) left .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (C.S.basis i) C.forward .snd))
      agrees = C.S.hom-agreement C.Coordinates left C.forward at
      e = compGroupEquiv (C.equivalence fin) (invGroupEquiv chart)
    abstract
      verifies : isEquiv (f .fst)
      verifies = subst isEquiv (funExt λ x → cong (invEq (chart .fst)) (sym (agrees x)) ∙ retEq (chart .fst) (f .fst x)) (e .fst .snd)
