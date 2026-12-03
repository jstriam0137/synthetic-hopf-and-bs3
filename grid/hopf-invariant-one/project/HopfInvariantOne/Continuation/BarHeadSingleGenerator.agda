{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BarHeadSingleGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; znots; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; isProp≤)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Point
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading

module At (range : Grading.Cutoffs) where
  private
    module B (r : ℕ) = Grading.In.At range 0 r
    module A (r : ℕ) = Point.Construction (B.P.Profile r) Scalars
    center : isContr (B.P.Profile 0)
    center .fst = (λ ()) , refl
    center .snd (f , p) = Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ ())
    module U = A.Point 0 center
  generator = U.basis .fst true
  -- The empty positive word is the only arity-zero basis element.
  module Into (w : ℕ) (K : ℕ → AbGroup ℓ-zero) where
    Values = (r : ℕ) → r ≤ w → AbGroupHom (B.Bar r) (K r)
    agree : (l v : Values) → l 0 zero-≤ .fst generator ≡ v 0 zero-≤ .fst generator →
      (r : ℕ) (b : r ≤ w) (x : B.Bar r .fst) → l r b .fst x ≡ v r b .fst x
    agree l v top zero b x = cong (l 0 b .fst) (sym (U.restores x)) ∙ test (A.sum 0 .fst x)
      ∙ cong (v 0 b .fst) (U.restores x)
      where
      test : (c : Scalars .fst) → l 0 b .fst (U.basis .fst c) ≡ v 0 b .fst (U.basis .fst c)
      test true = subst (λ bb → l 0 bb .fst generator ≡ v 0 bb .fst generator) (isProp≤ zero-≤ b) top
      test false = cong (l 0 b .fst) (IsGroupHom.pres1 (U.basis .snd)) ∙ IsGroupHom.pres1 (l 0 b .snd)
        ∙ sym (cong (v 0 b .fst) (IsGroupHom.pres1 (U.basis .snd)) ∙ IsGroupHom.pres1 (v 0 b .snd))
    agree l v top (suc r) b x = cong (l _ b .fst) (sym vanishes) ∙ IsGroupHom.pres1 (l _ b .snd)
      ∙ sym (IsGroupHom.pres1 (v _ b .snd)) ∙ cong (v _ b .fst) vanishes
      where vanishes = A.empty-support (suc r) (λ q → znots (q .snd)) .snd x
