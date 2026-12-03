{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainMatrixPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsGroupHom; compGroupEquiv; invGroupEquiv)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.FiniteCochainSameMatrix as Same

module At (I M O : AbGroup ℓ-zero) (f : I .fst → M .fst) (g : M .fst → O .fst) where
  module S = Same.At I M O f g using (F; G; Z; complex)
  abstract
    path : (p p' : S.F) (q q' : S.G) (z z' : S.Z) → S.complex p q z ≡ S.complex p' q' z'
    path p p' q q' z z' i = S.complex (isPropIsGroupHom (AbGroup→Group I) (AbGroup→Group M) p p' i)
      (isPropIsGroupHom (AbGroup→Group M) (AbGroup→Group O) q q' i) (isPropΠ (λ x → AbGroupStr.is-set (O .snd) _ _) z z' i)

abstract
  compose : (A B : AbGroup ℓ-zero) (C D : H.ShortComplex ℓ-zero) → C ≡ D
    → AbGroupEquiv A (H.Construction.Homology C) → AbGroupEquiv B (H.Construction.Homology D) → AbGroupEquiv A B
  compose A B C D e before after = compGroupEquiv before (compGroupEquiv middle (invGroupEquiv after))
    where
    middle : AbGroupEquiv (H.Construction.Homology C) (H.Construction.Homology D)
    middle = invEq (AbGroupPath (H.Construction.Homology C) (H.Construction.Homology D)) (cong H.Construction.Homology e)
