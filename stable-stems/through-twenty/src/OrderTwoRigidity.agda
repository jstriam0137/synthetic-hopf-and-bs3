{-# OPTIONS --safe --cubical --guardedness #-}
module OrderTwoRigidity where

-- Every automorphism of ℤ/2 fixes both elements. Consequently a mere
-- identification with ℤ/2 determines an actual group equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; groupEquivFun)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import GroupEquivalenceDescent using (Rigid; rigid-unique; rigid-select)
open IsGroupHom

C₂ = ℤGroup/ 2

module With {ℓ} {G : Group ℓ} (e : GroupEquiv C₂ G) where
  private module A = GroupStr (snd G)
  generator = groupEquivFun e fone

  nonzero : ¬ (generator ≡ A.1g)
  nonzero p = fzero≠fone {k = 0} (sym (retEq (fst e) fzero)
    ∙ cong (invEq (fst e)) (pres1 (snd e) ∙ sym p) ∙ retEq (fst e) fone)

  cases : (x : fst G) → (x ≡ A.1g) ⊎ (x ≡ generator)
  cases x = subst (λ y → (y ≡ A.1g) ⊎ (y ≡ generator)) (secEq (fst e) x)
    (ℤ/2-elim {A = λ i → (groupEquivFun e i ≡ A.1g) ⊎ (groupEquivFun e i ≡ generator)}
      (inl (pres1 (snd e))) (inr refl) (invEq (fst e) x))

  unique : (x : fst G) → ¬ (x ≡ A.1g) → x ≡ generator
  unique x nz with cases x
  ... | inl z = Empty.rec (nz z)
  ... | inr p = p

rigid : Rigid C₂
rigid e = ℤ/2-elim {A = λ x → groupEquivFun e x ≡ x} (pres1 (snd e))
  (ℤ/2-elim {A = λ x → ¬ (x ≡ fzero) → x ≡ fone}
    (λ p → Empty.rec (p refl)) (λ _ → refl) (With.generator e) (With.nonzero e))

unique-chart : ∀ {ℓ} {G : Group ℓ} → isProp (GroupEquiv C₂ G)
unique-chart = rigid-unique rigid

select : ∀ {ℓ} {G : Group ℓ} → T.∥ GroupEquiv C₂ G ∥₁ → GroupEquiv C₂ G
select = rigid-select rigid
