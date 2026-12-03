{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.NativePolynomialRowInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Row
import HopfInvariantOne.Algebra.DirectSumSelection as Sum

module At (n : ℕ) (G : AbGroup ℓ-zero) (f g : AbGroupHom (Full.A n) G) where
  module R = Row.At n using (module P; module Mv; module R; polynomial)
  module S = Sum.Construction R.Mv.Monomial (λ _ → Scalars)
  on-rows : (∀ r → f .fst (R.polynomial r) ≡ g .fst (R.polynomial r)) → ∀ x → f .fst x ≡ g .fst x
  on-rows proof x = cong (f .fst) (sym (R.Mv.decode-encode x)) ∙ S.hom-agreement G a b axis (R.Mv.encode .fst x) ∙ cong (g .fst) (R.Mv.decode-encode x)
    where
    a = compGroupHom R.Mv.decode-additive f
    b = compGroupHom R.Mv.decode-additive g
    representative : ∀ m → R.Mv.decode (S.basis m .fst true) ≡ R.polynomial (R.P.decode m)
    representative m = R.R.·IdL (R.Mv.monomial-value m) ∙ cong R.Mv.monomial-value (sym (Iso.sec R.P.presentation m))
    axis : ∀ m bit → a .fst (S.basis m .fst bit) ≡ b .fst (S.basis m .fst bit)
    axis m true = cong (f .fst) (representative m) ∙ proof (R.P.decode m) ∙ sym (cong (g .fst) (representative m))
    axis m false = IsGroupHom.pres1 (compGroupHom (S.basis m) a .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (S.basis m) b .snd))
