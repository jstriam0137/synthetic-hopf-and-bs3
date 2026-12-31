{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryQuotientTest where

-- Two homomorphisms killing the same cyclic summand with quotient
-- C₂. Any class detected by the first generates the second image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import CyclicAxes

exchange : {G H : Group₀} → GroupEquiv (DirProd G H) (DirProd H G)
exchange = isoToEquiv (iso (λ x → snd x , fst x) (λ x → snd x , fst x)
  (λ _ → refl) (λ _ → refl)) , makeIsGroupHom (λ _ _ → refl)

module At (m : ℕ) {G : Group₀}
  (e : GroupEquiv (DirProd (ℤGroup/ (2 + m)) (ℤGroup/ 2)) G) where
  module A = CyclicAxes.With m 0 e
  private
    module Map {H : Group₀} (f : GroupHom G H) (p : isInKer f A.left) where
      module Y = GroupStr (snd H)
      abstract
        value : (x : fst G) → fst f x ≡ pos (A.j x) ℤ[ H ]· fst f A.right
        value = A.Map.second f p refl

        cases : (x : fst G) → isInKer f x ⊎ (fst f x ≡ fst f A.right)
        cases x = subst (λ y → (y ≡ Y.1g) ⊎ (y ≡ fst f A.right)) (sym (value x))
          (ℤ/2-elim {A = λ i → (pos (fst i) ℤ[ H ]· fst f A.right ≡ Y.1g) ⊎
            (pos (fst i) ℤ[ H ]· fst f A.right ≡ fst f A.right)}
            (inl refl) (inr (Y.·IdR _)) (snd (invEq (fst e) x)))

  module Compare {H K : Group₀} (f : GroupHom G H) (g : GroupHom G K)
    (p : isInKer f A.left) (q : isInKer g A.left) where
    private
      module F = Map f p
      module D = Map g q
      abstract
        hits : (x : fst G) → ¬ isInKer f x → fst g x ≡ fst g A.right
        hits x nz = D.value x ∙ ℤ/2-elim
          {A = λ i → (¬ (pos (fst i) ℤ[ H ]· fst f A.right ≡ F.Y.1g)) →
            pos (fst i) ℤ[ K ]· fst g A.right ≡ fst g A.right}
          (λ n → Empty.rec (n refl)) (λ _ → D.Y.·IdR _)
          (snd (invEq (fst e) x)) (λ z → nz (F.value x ∙ z))

    abstract
      either : (x : fst G) → ¬ isInKer f x → (y : fst G) →
        isInKer g y ⊎ (fst g y ≡ fst g x)
      either x nz y with D.cases y
      ... | inl z = inl z
      ... | inr t = inr (t ∙ sym (hits x nz))

      zero : (x : fst G) → ¬ isInKer f x → isInKer g x → (y : fst G) → isInKer g y
      zero x nz z y with either x nz y
      ... | inl t = t
      ... | inr t = t ∙ z
