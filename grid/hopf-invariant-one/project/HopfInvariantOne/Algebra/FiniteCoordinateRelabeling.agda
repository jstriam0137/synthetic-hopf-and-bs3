{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteCoordinateRelabeling where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective; equivToIso)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (yes; no; Dec)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as C
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex

module At (I J : Type₀) (e : I ≃ J) (i-fin : isFinSet I) (j-fin : isFinSet J) where
  module A = C.Canonical I (isFinSet→Discrete i-fin) Scalars
  module B = C.Canonical J (isFinSet→Discrete j-fin) Scalars
  module R = Reindex.Reindex I J e Scalars
  private
    l : ∀ i → AbGroupHom A.S.Total Scalars
    l i = (λ x → A.forward .fst x i) , makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (A.forward .snd) x y) i
    r : ∀ j → AbGroupHom B.S.Total Scalars
    r j = (λ x → B.forward .fst x j) , makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (B.forward .snd) x y) j
    axis : ∀ i k b → l i .fst (A.S.basis k .fst b) ≡ r (e .fst i) .fst (R.forward .fst (A.S.basis k .fst b))
    axis i k b = decide (isFinSet→Discrete i-fin k i)
      where
      decide : Dec (k ≡ i) → l i .fst (A.S.basis k .fst b) ≡ r (e .fst i) .fst (R.forward .fst (A.S.basis k .fst b))
      decide (yes p) = A.coordinate-same k i p b ∙ sym (B.coordinate-same _ _ (cong (e .fst) p) b)
      decide (no ne) = A.basis-off-diagonal k i ne b ∙ sym (B.basis-off-diagonal _ _ (λ p → ne (isoFunInjective (equivToIso e) _ _ p)) b)
  coordinate : ∀ i x → A.forward .fst x i ≡ B.forward .fst (R.forward .fst x) (e .fst i)
  coordinate i = A.S.hom-agreement Scalars (l i) (compGroupHom R.forward (r (e .fst i))) (axis i)
