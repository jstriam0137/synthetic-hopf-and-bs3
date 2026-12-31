{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryKernelComparison where

-- A proper kernel containing the kernel of a parity is equal to it.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

module At {A B C : Group₀} (h : GroupHom A B) (p : GroupHom A C)
    (i : fst A)
    (cases : (y : fst B) → (y ≡ GroupStr.1g (snd B)) ⊎ (y ≡ fst h i))
    (proper : isInKer p i → Empty.⊥)
    (included : (x : fst A) → isInKer h x → isInKer p x) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

    abstract
      clash : (x : fst A) → isInKer p x → fst h x ≡ fst h i → Empty.⊥
      clash x q k = proper (sym (Z.·IdR _) ∙ cong (fst p i Z.·_)
        (sym (GroupTheory.inv1g C) ∙ cong Z.inv (sym q) ∙ sym (presinv (snd p) x))
        ∙ sym (pres· (snd p) _ _) ∙ included _ (pres· (snd h) i (X.inv x)
          ∙ cong₂ Y._·_ (sym k) (presinv (snd h) x) ∙ Y.·InvR _))
  abstract
    reverse : (x : fst A) → isInKer p x → isInKer h x
    reverse x q = Sum.rec (λ z → z) (λ t → Empty.rec (clash x q t)) (cases (fst h x))
