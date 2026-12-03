{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.HomogeneousScalarProbe where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; discreteℕ; isSetℕ)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

module At (I : Type₀) (deg : I → ℕ) (Y X : ℕ → AbGroup ℓ-zero) (pull : (d : ℕ) → AbGroupHom (Y d) (X d)) where
  Slice : ℕ → Type₀
  Slice d = Σ[ i ∈ I ] deg i ≡ d

  module For (value : I → Σ[ d ∈ ℕ ] Y d .fst) (law : ∀ i → value i .fst ≡ deg i) where
    private
      class : (d : ℕ) → Slice d → Y d .fst
      class d (i , eq) = subst (λ d → Y d .fst) (law i ∙ eq) (value i .snd)
    module Given (local : (d : ℕ) → Slice d → AbGroupHom (X d) Scalars)
      (one : ∀ d (i : Slice d) → local d i .fst (pull d .fst (class d i)) ≡ true)
      (off : ∀ d (i j : Slice d) → (i .fst ≡ j .fst → E.⊥) → local d i .fst (pull d .fst (class d j)) ≡ false) where
      projective : I → (d : ℕ) → AbGroupHom (X d) Scalars
      projective i d with discreteℕ (deg i) d
      ... | yes h = local d (i , h)
      ... | no ne = trivGroupHom {G = AbGroup→Group (X d)} {H = AbGroup→Group Scalars}
      universal : I → (d : ℕ) → AbGroupHom (Y d) Scalars
      universal i d = compGroupHom (pull d) (projective i d)

      away : ∀ i d → (deg i ≡ d → E.⊥) → (x : X d .fst) → projective i d .fst x ≡ false
      away i d ne x with discreteℕ (deg i) d
      ... | yes h = E.rec (ne h)
      ... | no p = refl
      private
        at-selected : ∀ i → universal i (deg i) .fst (class (deg i) (i , refl)) ≡ true
        at-selected i with discreteℕ (deg i) (deg i)
        ... | yes e = cong (λ z → local (deg i) (i , z) .fst (pull (deg i) .fst (class (deg i) (i , refl))))
          (isSetℕ _ _ e refl) ∙ one (deg i) (i , refl)
        ... | no ne = E.rec (ne refl)
        at-missing : ∀ i j → (i ≡ j → E.⊥) → universal i (deg j) .fst (class (deg j) (j , refl)) ≡ false
        at-missing i j ne with discreteℕ (deg i) (deg j)
        ... | yes e = off (deg j) (i , e) (j , refl) ne
        ... | no p = refl
        cast-read : ∀ i j → universal i (value j .fst) .fst (value j .snd) ≡ universal i (deg j) .fst (class (deg j) (j , refl))
        cast-read i j = cong (λ z → universal i (z .fst) .fst (z .snd))
          (λ h → (law j ∙ refl) h , subst-filler (λ d → Y d .fst) (law j ∙ refl) (value j .snd) h)
      abstract
        selected : ∀ i → universal i (value i .fst) .fst (value i .snd) ≡ true
        selected i = cast-read i i ∙ at-selected i
        missing : ∀ i j → (i ≡ j → E.⊥) → universal i (value j .fst) .fst (value j .snd) ≡ false
        missing i j ne = cast-read i j ∙ at-missing i j ne
