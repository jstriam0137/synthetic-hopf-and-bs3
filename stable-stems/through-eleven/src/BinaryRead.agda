{-# OPTIONS --safe --cubical --guardedness #-}
module BinaryRead where

-- On a cyclic source any nonzero binary character detects
-- all other binary characters, including those with larger codomain.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·)
open IsGroupHom

private
  module Two (A : Group₀) (a : fst A)
    (period : pos 2 ℤ[ A ]· a ≡ GroupStr.1g (snd A)) where
    open GroupStr (snd A)
    open GroupTheory A
    twice : a · a ≡ 1g
    twice = cong (a ·_) (sym (·IdR a)) ∙ period
    Either : fst A → Type₀
    Either x = (x ≡ 1g) ⊎ (x ≡ a)
    positive : (n : ℕ) → Either (pos n ℤ[ A ]· a)
    positive zero = inl refl
    positive (suc n) with positive n
    ... | inl p = inr (cong (a ·_) p ∙ ·IdR a)
    ... | inr p = inl (cong (a ·_) p ∙ twice)
    multiple : (z : ℤ) → Either (z ℤ[ A ]· a)
    multiple (pos n) = positive n
    multiple (negsuc n) with positive (suc n)
    ... | inl p = inl (ℤ·-negsuc A n a ∙ cong inv p ∙ inv1g)
    ... | inr p = inr (ℤ·-negsuc A n a ∙ cong inv p ∙ sym (invUniqueR twice))

module On {A B : Group₀} (a : fst A) (span : (x : fst A) → Σ[ n ∈ ℤ ] n ℤ[ A ]· a ≡ x)
  (f : GroupHom A B) where
  private module Y = GroupStr (snd B)
  abstract
    detects : ¬ ((x : fst A) → isInKer f x) → ¬ isInKer f a
    detects nz p = nz λ x → let n = fst (span x) in
      cong (fst f) (sym (snd (span x))) ∙ homPresℤ· f a n
        ∙ cong (n ℤ[ B ]·_) p ∙ rUnitℤ· B n

    transfer : ¬ isInKer f a → pos 2 ℤ[ B ]· fst f a ≡ Y.1g →
      {C : Group₀} (g : GroupHom A C) → pos 2 ℤ[ C ]· fst g a ≡ GroupStr.1g (snd C) →
      (x : fst A) → isInKer f x → isInKer g x
    transfer nz p {C} g q x e = Sum.rec (λ r → cong snd r)
      (λ r → Empty.rec (nz (sym (cong fst r) ∙ e)))
      (subst D.Either (sym (homPresℤ· h a (fst (span x))) ∙ cong (fst h) (snd (span x)))
        (D.multiple (fst (span x))))
      where
      h : GroupHom A (DirProd B C)
      h = (λ y → fst f y , fst g y) , makeIsGroupHom λ y z i →
        pres· (snd f) y z i , pres· (snd g) y z i
      module D = Two (DirProd B C) (fst h a) (λ i → p i , q i)
