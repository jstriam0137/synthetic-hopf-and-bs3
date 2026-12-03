{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCobarComplex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarBarFaces as Faces
import HopfInvariantOne.Algebra.ExteriorBarBasis as Count
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Basis
import HopfInvariantOne.Comparison.Homology as HC

module At (n : ℕ) where
  module F = Faces.At n
  module B = F.B
  module H = Basis.Construction n
  open F.Level using (coordinates; Vector)
  forward : ∀ r → AbGroupHom (B.At.Group r) (Vector r)
  forward r = GroupEquiv→GroupHom (coordinates r)
  backward : ∀ r → AbGroupHom (Vector r) (B.At.Group r)
  backward r = GroupEquiv→GroupHom (invGroupEquiv (coordinates r))
  private
    conjugate : ∀ r → AbGroupHom (Vector r) (Vector (suc r))
    conjugate r = compGroupHom (compGroupHom (backward r) (B.d r)) (forward (suc r))
    formula : ∀ r f → conjugate r .fst f ≡ F.Q.n-step f
    formula r f = sym (F.differential r (backward r .fst f))
      ∙ cong F.Q.n-step (secEq (coordinates r .fst) f)

  differential : ∀ r → AbGroupHom (Vector r) (Vector (suc r))
  differential r .fst = F.Q.n-step
  differential r .snd = makeIsGroupHom λ f g → sym (formula r _)
    ∙ IsGroupHom.pres· (conjugate r .snd) f g ∙ cong₂ (AbGroupStr._+_ (Vector (suc r) .snd)) (formula r f) (formula r g)

  private
    abstract
      square : ∀ r f → F.Q.n-step (F.Q.n-step f) ≡ AbGroupStr.0g (Vector (suc (suc r)) .snd)
      square r f = sym (cong (λ g → F.Q.n-step (F.Q.n-step g)) (secEq (coordinates r .fst) f))
        ∙ cong F.Q.n-step (F.differential r x) ∙ F.differential (suc r) (B.d r .fst x)
        ∙ cong (forward (suc (suc r)) .fst) (B.d-squared r x)
        ∙ IsGroupHom.pres1 (forward (suc (suc r)) .snd)
        where
        x : B.At.Group r .fst
        x = backward r .fst f

  complex : ℕ → HC.ShortComplex ℓ-zero
  complex q .HC.ShortComplex.Incoming = Vector q
  complex q .HC.ShortComplex.Middle = Vector (suc q)
  complex q .HC.ShortComplex.Outgoing = Vector (suc (suc q))
  complex q .HC.ShortComplex.incoming = differential q
  complex q .HC.ShortComplex.outgoing = differential (suc q)
  complex q .HC.ShortComplex.square-zero = square q

  chain : ∀ q → HC.ChainMap (H.complex q) (complex q)
  chain q .HC.ChainMap.onIncoming = forward q
  chain q .HC.ChainMap.onMiddle = forward (suc q)
  chain q .HC.ChainMap.onOutgoing = forward (suc (suc q))
  chain q .HC.ChainMap.incoming-square x = sym (F.differential q x)
  chain q .HC.ChainMap.outgoing-square x = sym (F.differential (suc q) x)

