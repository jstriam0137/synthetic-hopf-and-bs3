{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MaximalTensorSynthesis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (Bool; true; false; _and_; _⊕_)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.Data.Empty as E
open import Cubical.Algebra.CommRing using (CommRingStr)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono; compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates
import HopfInvariantOne.Algebra.FiniteBlockParity as Fold
import HopfInvariantOne.Algebra.MaximalSquarefreeRelation as Maximum

-- Reads above the diagonal may be arbitrary. Isolating a maximal
-- selected coefficient in each putative relation suffices for injectivity.
module At (I : Type₀) (order : isFinOrd I) (length : I → ℕ) (H : AbGroup ℓ-zero) where
  private
    finite = isFinOrd→isFinSet order
    module P = Fold.At order using (parity; parity-add; single)
    module B = CommRingStr (BoolCR .snd)
  module C = Coordinates.Canonical I (isFinSet→Discrete finite) Scalars using
    (module S; Coordinates; forward; equivalence; basis-diagonal; basis-off-diagonal)
  module From (v : I → H .fst) (synthesis : AbGroupHom C.S.Total H)
    (generator : ∀ i → synthesis .fst (C.S.basis i .fst true) ≡ v i)
    (read : I → AbGroupHom H Scalars) (on : ∀ i → read i .fst (v i) ≡ true)
    (off : ∀ i j → length j ≤ length i → (j ≡ i → E.⊥) → read i .fst (v j) ≡ false) where
    private
      entry : I → I → Bool
      entry i j = read i .fst (v j)
      module A = Maximum.At.Matrix order length entry on off using (row; kernel)
      row-hom : (i : I) → AbGroupHom C.Coordinates Scalars
      row-hom i .fst c = A.row c i
      row-hom i .snd = makeIsGroupHom λ c d →
        cong P.parity (funExt (λ j → B.·DistL+ (c j) (d j) (entry i j))) ∙ P.parity-add _ _
      basis : ∀ i j → A.row (C.forward .fst (C.S.basis j .fst true)) i ≡ entry i j
      basis i j = P.single j (λ k → c k and entry i k)
        (λ k ne → cong (_and entry i k) (C.basis-off-diagonal j k (λ e → ne (sym e)) true))
        ∙ cong (_and entry i j) (C.basis-diagonal j true)
        where c = C.forward .fst (C.S.basis j .fst true)
      left right : I → AbGroupHom C.S.Total Scalars
      left i = compGroupHom synthesis (read i)
      right i = compGroupHom C.forward (row-hom i)
      basis-agrees : ∀ i j b → left i .fst (C.S.basis j .fst b) ≡ right i .fst (C.S.basis j .fst b)
      basis-agrees i j true = cong (read i .fst) (generator j) ∙ sym (basis i j)
      basis-agrees i j false = cong (left i .fst) (IsGroupHom.pres1 (C.S.basis j .snd)) ∙ IsGroupHom.pres1 (left i .snd)
        ∙ sym (cong (right i .fst) (IsGroupHom.pres1 (C.S.basis j .snd)) ∙ IsGroupHom.pres1 (right i .snd))
      agrees : ∀ i x → read i .fst (synthesis .fst x) ≡ A.row (C.forward .fst x) i
      agrees i = C.S.hom-agreement Scalars (left i) (right i) (basis-agrees i)
      kernel : ∀ x → synthesis .fst x ≡ AbGroupStr.0g (H .snd) → x ≡ (AbGroupStr.0g (C.S.Total .snd))
      kernel x p = sym (retEq equiv x) ∙ cong (invEq equiv)
        (funExt (A.kernel (C.forward .fst x) killed) ∙ sym (IsGroupHom.pres1 (C.forward .snd))) ∙ retEq equiv (AbGroupStr.0g (C.S.Total .snd))
        where
        equiv = C.equivalence finite .fst
        killed : ∀ i → A.row (C.forward .fst x) i ≡ false
        killed i = sym (agrees i x) ∙ cong (read i .fst) p ∙ IsGroupHom.pres1 (read i .snd)
    independent : ∀ a b → synthesis .fst a ≡ synthesis .fst b → a ≡ b
    independent a b = isInjective→isMono synthesis kernel
