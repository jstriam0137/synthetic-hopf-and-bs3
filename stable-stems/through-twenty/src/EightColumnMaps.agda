{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightColumnMaps where

-- A homomorphism on the two binary coordinates is determined by
-- its action on the axes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import SplitKernel using (C₂; Klein; e₁; e₂)
open IsGroupHom

module At {G : Group₀} (f g : GroupHom Klein G) where
  private module A = GroupStr (snd G)
  abstract
    agree : fst f e₁ ≡ fst g e₁ → fst f e₂ ≡ fst g e₂ → (x : fst Klein) → fst f x ≡ fst g x
    agree p q (i , j) = ℤ/2-elim {A = λ u → (v : fst C₂) → R (u , v)}
      (ℤ/2-elim {A = λ v → R ((0 , tt) , v)} (pres1 (snd f) ∙ sym (pres1 (snd g))) q)
      (ℤ/2-elim {A = λ v → R ((1 , tt) , v)} p (pres· (snd f) e₁ e₂
        ∙ cong₂ A._·_ p q ∙ sym (pres· (snd g) e₁ e₂))) i j
      where
      R : fst Klein → Type₀
      R x = fst f x ≡ fst g x
