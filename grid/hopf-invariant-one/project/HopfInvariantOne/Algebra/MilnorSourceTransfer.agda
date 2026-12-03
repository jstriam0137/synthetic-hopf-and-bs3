{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorSourceTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.MilnorFirstLineUnique as Unique
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.WangBigradedOperations as O

module At {S T : AbGroup ℓ-zero} (s : AbGroupEquiv S (O.At.Source 0)) (t : AbGroupEquiv T (O.At.Source 0))
  (map : AbGroupHom S T) (z : S .fst) (nonzero : map .fst z ≡ AbGroupStr.0g (T .snd) → ⊥) where
  private
    reflects : {A B : AbGroup ℓ-zero} (e : AbGroupEquiv A B) (x : A .fst) → e .fst .fst x ≡ AbGroupStr.0g (B .snd) → x ≡ AbGroupStr.0g (A .snd)
    reflects {A} e x p = sym (retEq (e .fst) x) ∙ cong (invEq (e .fst)) (p ∙ sym (IsGroupHom.pres1 (e .snd))) ∙ retEq (e .fst) (AbGroupStr.0g (A .snd))
    z-unit : s .fst .fst z ≡ H.class 4
    z-unit = Unique.nonzero-is-h 4 (s .fst .fst z) (λ p → nonzero (cong (map .fst) (reflects s z p) ∙ IsGroupHom.pres1 (map .snd)))
  image-unit : t .fst .fst (map .fst (invEq (s .fst) (H.class 4))) ≡ H.class 4
  image-unit = cong (λ x → t .fst .fst (map .fst x)) (cong (invEq (s .fst)) (sym z-unit) ∙ retEq (s .fst) z)
    ∙ Unique.nonzero-is-h 4 (t .fst .fst (map .fst z)) (λ p → nonzero (reflects t (map .fst z) p))
