{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteTriangularRawReads where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _⊕_; and-zeroʳ; and-identityʳ)
open import Cubical.Data.FinSet.Base using (isFinOrd; FinSet; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete; isFinSetBool)
open import Cubical.Data.FinSet.Constructors using (isFinSet→)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; isInjective→isMono)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.FiniteEmbeddingSaturation using (saturate)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex)
import HopfInvariantOne.Algebra.FiniteLexLeadingKernel as K
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Direct

module At (I : Type₀) (order : isFinOrd I) {n : ℕ} (key : I → Heights n) (distinct : ∀ i j → key i ≡ key j → i ≡ j) where
  private
    fin = isFinOrd→isFinSet order
    distribute : ∀ x y c → (x ⊕ y) and c ≡ (x and c) ⊕ (y and c)
    distribute x y false = and-zeroʳ _ ∙ sym (cong₂ _⊕_ (and-zeroʳ x) (and-zeroʳ y))
    distribute x y true = and-identityʳ _ ∙ sym (cong₂ _⊕_ (and-identityʳ x) (and-identityʳ y))
  module D = Direct.Canonical I (isFinSet→Discrete fin) Scalars
  module L = K.At order key distinct using (module S; module Matrix)
  module From (H : AbGroup ℓ-zero) (e : AbGroupEquiv D.S.Total H) (read : I → AbGroupHom H Scalars) where
    axis : I → H .fst
    axis i = e .fst .fst (D.S.basis i .fst true)
    forward : AbGroupHom H D.Coordinates
    forward = (λ x i → read i .fst x) , makeIsGroupHom (λ x y → funExt λ i → IsGroupHom.pres· (read i .snd) x y)
    module Given (diagonal : ∀ i → read i .fst (axis i) ≡ true)
      (above : ∀ i j → Lex (key j) (key i) → read i .fst (axis j) ≡ false) where
      private
        entry : I → I → Bool
        entry = λ i j → read i .fst (axis j)
        module M = L.Matrix entry diagonal above using (row; kernel)
        table : AbGroupHom D.Coordinates D.Coordinates
        table .fst = M.row
        table .snd = makeIsGroupHom λ c d → funExt λ i → cong L.S.parity (funExt (λ j → distribute (c j) (d j) (entry i j)))
          ∙ L.S.parity-add (λ j → c j and entry i j) (λ j → d j and entry i j)
        mono : isMono table
        mono = isInjective→isMono table λ c zero → funExt (M.kernel c (funExt⁻ zero))
        Q : FinSet ℓ-zero
        Q = D.Coordinates .fst , isFinSet→ (I , fin) (Bool , isFinSetBool)
        iso-table : AbGroupEquiv D.Coordinates D.Coordinates
        iso-table .fst = table .fst , isEmbedding×isSurjection→isEquiv
          (injEmbedding (AbGroupStr.is-set (D.Coordinates .snd)) mono , saturate Q Q (table .fst) (λ _ _ p → mono p) ≤-refl)
        iso-table .snd = table .snd
        input = compGroupHom D.forward table
        output = compGroupHom (GroupEquiv→GroupHom e) forward
        at : ∀ j b → input .fst (D.S.basis j .fst b) ≡ output .fst (D.S.basis j .fst b)
        at j false = IsGroupHom.pres1 (compGroupHom (D.S.basis j) input .snd)
          ∙ sym (IsGroupHom.pres1 (compGroupHom (D.S.basis j) output .snd))
        at j true = funExt λ i → L.S.single j _ (λ k ne → cong (_and entry i k) (D.basis-off-diagonal j k (λ p → ne (sym p)) true))
          ∙ cong (_and entry i j) (D.basis-diagonal j true)
        agrees = D.S.hom-agreement D.Coordinates input output at
        reference = compGroupEquiv (invGroupEquiv e) (compGroupEquiv (D.equivalence fin) iso-table)
      abstract
        verifies : isEquiv (forward .fst)
        verifies = subst isEquiv (funExt λ x → agrees (invEq (e .fst) x) ∙ cong (forward .fst) (secEq (e .fst) x)) (reference .fst .snd)
