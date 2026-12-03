{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ScalarSingletonSupport where

-- A finite F₂ vector supported on at most one selected index is
-- determined by the additive sum over that selection. No assumption
-- that an index satisfying the selection actually exists is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.FinSet using (isFinSet)
open import Cubical.Relation.Nullary using (Discrete; ¬_; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Finite
import HopfInvariantOne.Algebra.ScalarBasisRead as R

private
  untrue : (b : Bool) → ¬ (b ≡ true) → b ≡ false
  untrue false h = refl
  untrue true h = Empty.rec (h refl)

module Construction (I : Type₀) (disc : Discrete I) (finite : isFinSet I) where
  module V = Finite.Canonical I disc AC.Scalars
  module S = V.S
  point : (i : I) → AbGroupHom S.Total AC.Scalars
  point i .fst x = V.forward .fst x i
  point i .snd = makeIsGroupHom λ x y → cong (λ f → f i) (IsGroupHom.pres· (V.forward .snd) x y)
  ext : (x y : S.Total .fst) → ((i : I) → point i .fst x ≡ point i .fst y) → x ≡ y
  ext x y p = sym (retEq e x) ∙ cong (invEq e) (funExt p) ∙ retEq e y
    where e = V.equivalence finite .fst

  module Selection (flag : I → Bool) (unique : (i j : I) → flag i ≡ true → flag j ≡ true → i ≡ j) where
    module F = R.Construction I flag
    at-selected : (i : I) → flag i ≡ true → (x : S.Total .fst) → point i .fst x ≡ F.read .fst x
    at-selected i chosen = S.hom-agreement AC.Scalars (point i) F.read basis
      where
      true-case : (j : I) → point i .fst (S.basis j .fst true) ≡ flag j
      true-case j with disc j i
      ... | yes p = sym (cong flag p ∙ chosen)
      ... | no diff = sym (untrue (flag j) (λ z → diff (unique j i z chosen)))
      basis : (j : I) (b : Bool) → point i .fst (S.basis j .fst b) ≡ F.read .fst (S.basis j .fst b)
      basis j true = true-case j ∙ sym (F.on-basis j)
      basis j false = cong (point i .fst) (IsGroupHom.pres1 (S.basis j .snd)) ∙ IsGroupHom.pres1 (point i .snd)
        ∙ sym (IsGroupHom.pres1 (F.read .snd)) ∙ cong (F.read .fst) (sym (IsGroupHom.pres1 (S.basis j .snd)))

    Supported : S.Total .fst → Type₀
    Supported x = (i : I) → flag i ≡ false → point i .fst x ≡ false
    reflects : (x y : S.Total .fst) → Supported x → Supported y → F.read .fst x ≡ F.read .fst y → x ≡ y
    reflects x y sx sy same = ext x y λ i → branch i (flag i) refl
      where
      branch : (i : I) (b : Bool) → flag i ≡ b → point i .fst x ≡ point i .fst y
      branch i false h = sx i h ∙ sym (sy i h)
      branch i true h = at-selected i h x ∙ same ∙ sym (at-selected i h y)
    zero-supported : Supported (AbGroupStr.0g (S.Total .snd))
    zero-supported i _ = IsGroupHom.pres1 (point i .snd)
    reflects-zero : (x : S.Total .fst) → Supported x → F.read .fst x ≡ false → x ≡ AbGroupStr.0g (S.Total .snd)
    reflects-zero x support h = reflects x (AbGroupStr.0g (S.Total .snd)) support zero-supported (h ∙ sym (IsGroupHom.pres1 (F.read .snd)))
