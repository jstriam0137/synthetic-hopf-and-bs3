{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CochainHomologyClasses where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC

module At (C : HC.ShortComplex ℓ-zero) where
  module H = HC.Construction C
  abstract
    agree : (A : AbGroup ℓ-zero) (f g : H.Homology .fst → A .fst)
      → (∀ v → f (H.class v) ≡ g (H.class v)) → ∀ h → f h ≡ g h
    agree A f g p h = PT.rec (AbGroupStr.is-set (A .snd) (f h) (g h))
      (λ z → subst (λ a → f a ≡ g a) (z .snd) (p (z .fst))) (H.class-surjective h)

module Map (C D : HC.ShortComplex ℓ-zero) (p : HC.ChainMap C D) where
  module A = HC.Construction C
  module B = HC.Construction D
  module P = HC.Induced {source = C} {target = D} p
  abstract
    class-law : ∀ v → P.onHomology (A.class v) ≡ B.class (P.onCycles v)
    class-law v = refl
