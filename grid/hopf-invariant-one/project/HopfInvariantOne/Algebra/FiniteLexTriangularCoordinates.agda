{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteLexTriangularCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _⊕_; and-zeroʳ; and-identityʳ)
open import Cubical.Data.FinSet.Base using (FinSet; isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete; isFinSetBool)
open import Cubical.Data.FinSet.Constructors using (isFinSet→)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono; GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.FiniteEmbeddingSaturation using (saturate)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex)
import HopfInvariantOne.Algebra.FiniteLexLeadingKernel as Kernel

private
  distribute : ∀ x y c → (x ⊕ y) and c ≡ (x and c) ⊕ (y and c)
  distribute x y false = and-zeroʳ (x ⊕ y) ∙ sym (cong₂ _⊕_ (and-zeroʳ x) (and-zeroʳ y))
  distribute x y true = and-identityʳ (x ⊕ y) ∙ sym (cong₂ _⊕_ (and-identityʳ x) (and-identityʳ y))

module At {I : Type₀} (ord : isFinOrd I) {n : ℕ} (key : I → Heights n)
  (distinct : ∀ i j → key i ≡ key j → i ≡ j) where
  private
    finite = isFinOrd→isFinSet ord
    Iₛ : FinSet ℓ-zero
    Iₛ = I , finite
    X : AbGroup ℓ-zero
    X = ΠAbGroup {X = I} (λ _ → Scalars)
    F : FinSet ℓ-zero
    F = X .fst , isFinSet→ Iₛ (Bool , isFinSetBool)
    module K = Kernel.At ord key distinct using (module S; module Matrix)
    dec = isFinSet→Discrete finite

  delta : I → I → Bool
  delta j i with dec i j
  ... | yes e = true
  ... | no ne = false
  same : ∀ j → delta j j ≡ true
  same j with dec j j
  ... | yes p = refl
  ... | no ne = Empty.rec (ne refl)
  other : ∀ j i → (i ≡ j → Empty.⊥) → delta j i ≡ false
  other j i neq with dec i j
  ... | yes p = Empty.rec (neq p)
  ... | no ne = refl

  module Given (H : AbGroup ℓ-zero) (classes : I → H .fst) (raw : I → AbGroupHom H Scalars)
    (diagonal : ∀ i → raw i .fst (classes i) ≡ true)
    (above : ∀ i j → Lex (key j) (key i) → raw i .fst (classes j) ≡ false) where
    private
      entry : I → I → Bool
      entry i j = raw i .fst (classes j)
      module M = K.Matrix entry diagonal above using (row; kernel)
      matrix : AbGroupHom X X
      matrix .fst = M.row
      matrix .snd = makeIsGroupHom (λ c d → funExt (λ i →
        cong K.S.parity (funExt (λ j → distribute (c j) (d j) (entry i j)))
        ∙ K.S.parity-add (λ j → c j and entry i j) (λ j → d j and entry i j)))
      mono : isMono matrix
      mono = isInjective→isMono matrix (λ x p → funExt (M.kernel x (funExt⁻ p)))
      forward : AbGroupHom H X
      forward .fst x i = raw i .fst x
      forward .snd = makeIsGroupHom (λ a b → funExt (λ i → IsGroupHom.pres· (raw i .snd) a b))
      on-axis : ∀ j → matrix .fst (delta j) ≡ forward .fst (classes j)
      on-axis j = funExt (λ i → K.S.single j (λ b → delta j b and entry i b)
        (λ b ne → cong (_and entry i b) (other j b ne)) ∙ cong (_and entry i j) (same j))
      axis : ∀ i → AbGroupHom X Scalars
      axis i .fst v = v i
      axis i .snd = makeIsGroupHom (λ _ _ → refl)
    abstract
      matrix-equiv : AbGroupEquiv X X
      matrix-equiv .fst = matrix .fst , isEmbedding×isSurjection→isEquiv
        (injEmbedding (AbGroupStr.is-set (X .snd)) mono , saturate F F (matrix .fst) (λ _ _ e → mono e) ≤-refl)
      matrix-equiv .snd = matrix .snd
      inverse : AbGroupEquiv X X
      inverse = invGroupEquiv matrix-equiv
      -- The corrected functional is the inverse square matrix applied to
      -- the vector of actual reads, followed by a coordinate projection.
      corrected : I → AbGroupHom H Scalars
      corrected i = compGroupHom forward (compGroupHom (GroupEquiv→GroupHom inverse) (axis i))
      reads : ∀ i j → corrected i .fst (classes j) ≡ delta j i
      reads i j = cong (λ v → inverse .fst .fst v i) (sym (on-axis j))
        ∙ cong (λ v → v i) (retEq (matrix-equiv .fst) (delta j))
      selected : ∀ i → corrected i .fst (classes i) ≡ true
      selected i = reads i i ∙ same i
      missing : ∀ i j → (i ≡ j → Empty.⊥) → corrected i .fst (classes j) ≡ false
      missing i j ne = reads i j ∙ other j i ne
