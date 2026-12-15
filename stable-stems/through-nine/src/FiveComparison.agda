{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveComparison where

-- A choice of the ordered-pair map is only needed inside the proof.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
import StemSeven.JamesReading as J
import StemSeven.JamesFinite as F
import StemSeven.JamesFiniteNull as N
import FiveRange
import FiveColumns
open import FiveFibreCore using (James; Comparison)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S

module On (h : James) (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse) where
  stage = h ∘∙ F.read-three

  abstract
    comparison : Comparison h
    comparison A two = FiveRange.On.embedding (fst h) A
      (FiveColumns.On.eight h p A two) (FiveColumns.On.twelve h p A two)

    agreement : stage ∘∙ N.include ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse
    agreement = ∘∙-assoc h F.read-three N.include ∙ cong (h ∘∙_) N.read-agrees ∙ p

    onto : isSurjective (π'∘∙Hom 13 stage) → isSurjective (π'∘∙Hom 13 h)
    onto sur y = T.map (λ { (v , q) → fst (π'∘∙Hom 13 F.read-three) v , triangle v ∙ q }) (sur y)
      where
      triangle : (v : _) → fst (π'∘∙Hom 13 h) (fst (π'∘∙Hom 13 F.read-three) v)
        ≡ fst (π'∘∙Hom 13 stage) v
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂ (sym (∘∙-assoc h F.read-three f))
