{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ReaderSourceGroupTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective)

module At (Z : AbGroup ℓ-zero) where
  Hom : AbGroup ℓ-zero → Type₀
  Hom A = AbGroupHom A Z
  injective : {A B : AbGroup ℓ-zero} (p : A ≡ B) (f : Hom A) → isInjective f → isInjective (subst Hom p f)
  injective {A} p f h = J (λ B p → isInjective (subst Hom p f)) (subst isInjective (sym (substRefl {B = Hom} {x = A} f)) h) p
