{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCochainSameMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; isMono→isInjective)
import HopfInvariantOne.Comparison.Homology as H

module At (I M O : AbGroup ℓ-zero) (f : I .fst → M .fst) (g : M .fst → O .fst) where
  F G Z : Type₀
  F = IsGroupHom (AbGroup→Group I .snd) f (AbGroup→Group M .snd)
  G = IsGroupHom (AbGroup→Group M .snd) g (AbGroup→Group O .snd)
  Z = ∀ x → g (f x) ≡ AbGroupStr.0g (O .snd)
  complex : F → G → Z → H.ShortComplex ℓ-zero
  complex p q z .H.ShortComplex.Incoming = I
  complex p q z .H.ShortComplex.Middle = M
  complex p q z .H.ShortComplex.Outgoing = O
  complex p q z .H.ShortComplex.incoming = f , p
  complex p q z .H.ShortComplex.outgoing = g , q
  complex p q z .H.ShortComplex.square-zero = z
  module Proof (p p' : F) (q q' : G) (z z' : Z) where
    private
      C = complex p q z
      D = complex p' q' z'
      chain : H.ChainMap C D
      chain .H.ChainMap.onIncoming = idGroupHom {G = AbGroup→Group I}
      chain .H.ChainMap.onMiddle = idGroupHom {G = AbGroup→Group M}
      chain .H.ChainMap.onOutgoing = idGroupHom {G = AbGroup→Group O}
      chain .H.ChainMap.incoming-square x = refl
      chain .H.ChainMap.outgoing-square x = refl
      module Map = H.Induced {source = C} {target = D} chain using (homology-equivalence-from-middle-equiv)
    abstract
      equivalence : AbGroupEquiv (H.Construction.Homology C) (H.Construction.Homology D)
      equivalence = Map.homology-equivalence-from-middle-equiv (idEquiv (M .fst) .snd) (isEquiv→isSurjection (idEquiv (I .fst) .snd))
        (isMono→isInjective (idGroupHom {G = AbGroup→Group O}) (λ e → e))
  compare = Proof.equivalence
