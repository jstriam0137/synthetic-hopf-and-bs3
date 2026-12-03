{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.CoordinateComplexComparison where

-- A componentwise coordinate equivalence carries an actual short
-- complex to its specified coordinate differentials.  Their square-zero
-- law and the actual quotient-homology equivalence are consequences.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
import HopfInvariantOne.Comparison.Homology as H

module Conjugate {ℓ : Level} (source : H.ShortComplex ℓ)
  (A B C : AbGroup ℓ)
  (e₀ : AbGroupEquiv (H.ShortComplex.Incoming source) A)
  (e₁ : AbGroupEquiv (H.ShortComplex.Middle source) B)
  (e₂ : AbGroupEquiv (H.ShortComplex.Outgoing source) C)
  (incoming : AbGroupHom A B) (outgoing : AbGroupHom B C)
  (incoming-square : (x : H.ShortComplex.Incoming source .fst)
    → e₁ .fst .fst (H.ShortComplex.incoming source .fst x) ≡ incoming .fst (e₀ .fst .fst x))
  (outgoing-square : (x : H.ShortComplex.Middle source .fst)
    → e₂ .fst .fst (H.ShortComplex.outgoing source .fst x) ≡ outgoing .fst (e₁ .fst .fst x)) where

  square-zero : (a : A .fst) → outgoing .fst (incoming .fst a) ≡ AbGroupStr.0g (C .snd)
  square-zero a = cong (λ z → outgoing .fst (incoming .fst z)) (sym (secEq (e₀ .fst) a))
    ∙ cong (outgoing .fst) (sym (incoming-square x))
    ∙ sym (outgoing-square (H.ShortComplex.incoming source .fst x))
    ∙ cong (e₂ .fst .fst) (H.ShortComplex.square-zero source x)
    ∙ IsGroupHom.pres1 (e₂ .snd)
    where
    x = invEq (e₀ .fst) a

  target : H.ShortComplex ℓ
  H.ShortComplex.Incoming target = A
  H.ShortComplex.Middle target = B
  H.ShortComplex.Outgoing target = C
  H.ShortComplex.incoming target = incoming
  H.ShortComplex.outgoing target = outgoing
  H.ShortComplex.square-zero target = square-zero

  comparison : H.ChainMap source target
  H.ChainMap.onIncoming comparison = GroupEquiv→GroupHom e₀
  H.ChainMap.onMiddle comparison = GroupEquiv→GroupHom e₁
  H.ChainMap.onOutgoing comparison = GroupEquiv→GroupHom e₂
  H.ChainMap.incoming-square comparison = incoming-square
  H.ChainMap.outgoing-square comparison = outgoing-square

  module Source = H.Construction source
  module Target = H.Construction target
  module Induced = H.Induced comparison

  homology-equivalence : AbGroupEquiv Source.Homology Target.Homology
  homology-equivalence = Induced.homology-equivalence-from-middle-equiv
    (e₁ .fst .snd) (isEquiv→isSurjection (e₀ .fst .snd))
    (λ x killed → sym (retEq (e₂ .fst) x)
      ∙ cong (invEq (e₂ .fst)) (killed ∙ sym (IsGroupHom.pres1 (e₂ .snd)))
      ∙ retEq (e₂ .fst) _)
