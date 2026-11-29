{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveComparison where

-- The original selected comparison criterion: a factorization of the
-- literal middle difference through the actual projective Hopf map
-- forces preservation of the specified CD product.  The factorization
-- remains the original explicit hypothesis; its nullity is produced.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.Selected.HopfStage using (sphere3-multiply; sphere3-unit-right)
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveCoverChart as Cover
import SyntheticGeometry.BS3.Selected.ProjectiveCover as Null

module Comparison {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
  middle-difference : S₊ 3 → S₊ 3 → typ (Ω B)
  middle-difference a x = (sym (e .fst .fst a) ∙ e .fst .fst (sphere3-multiply a x)) ∙ sym (e .fst .fst x)

  middle-unit : (a : S₊ 3) → middle-difference a (ptSn 3) ≡ refl
  middle-unit a = cong (λ z → (sym (e .fst .fst a) ∙ z) ∙ sym (e .fst .fst (ptSn 3)))
      (cong (e .fst .fst) (sphere3-unit-right a))
    ∙ cong (_∙ sym (e .fst .fst (ptSn 3))) (lCancel (e .fst .fst a))
    ∙ sym (lUnit (sym (e .fst .fst (ptSn 3)))) ∙ cong sym (e .snd)

  module Factorization (k : S₊ 3 → Plane → typ (Ω B))
    (factor : (a x : S₊ 3)
      → middle-difference a x ≡ k a (Cover.cover (Hopf.sphere-eta .fst x))) where

    residual-null : (a x : S₊ 3) → middle-difference a x ≡ refl
    residual-null a x = factor a x
      ∙ Null.LoopTarget.selected-projective-hopf-null B (k a) x
      ∙ sym (Null.LoopTarget.selected-projective-hopf-null B (k a) (ptSn 3))
      ∙ sym (factor a (ptSn 3)) ∙ middle-unit a

    preserves-product : (a x : S₊ 3)
      → e .fst .fst (sphere3-multiply a x) ≡ e .fst .fst a ∙ e .fst .fst x
    preserves-product a x = isoFunInjective (equivToIso translated) _ _
      (residual-null a x ∙ sym unit-value)
      where
      p = e .fst .fst a
      q = e .fst .fst x
      translated : typ (Ω B) ≃ typ (Ω B)
      translated = compEquiv (compPathlEquiv (sym p)) (compPathrEquiv (sym q))
      unit-value : (sym p ∙ (p ∙ q)) ∙ sym q ≡ refl
      unit-value = cong (_∙ sym q)
          (assoc (sym p) p q ∙ cong (_∙ q) (lCancel p) ∙ sym (lUnit q))
        ∙ rCancel q

    agrees-with-loop-product : (a x : S₊ 3)
      → sphere3-multiply a x ≡ invEq (e .fst) (e .fst .fst a ∙ e .fst .fst x)
    agrees-with-loop-product a x = isoFunInjective (equivToIso (e .fst)) _ _
      (preserves-product a x ∙ sym (secEq (e .fst) (e .fst .fst a ∙ e .fst .fst x)))
