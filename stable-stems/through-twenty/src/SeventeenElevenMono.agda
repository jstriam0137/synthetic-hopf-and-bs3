{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenElevenMono where

-- W₁₁ is 3σ₁₁ν₁₈. The reverse null-Hopf relation therefore
-- kills W₁₁σ₂₁. This determines the full E₁₁ kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (module StableRight; ν)
open import SuspensionComposition using (iterate; module Post)
import CyclicComposition
import JamesGap
import NullHopf
import TenthDetection
import MarkedNullHopf
open ST using (∣_∣₂)
open IsGroupHom

module Eleven = JamesGap.At 9 25
open Eleven public using () renaming (E to E₁₁)
private
  module Product = CyclicComposition.At 7 12 (S₊∙ 18) 22 238
    (third-stem 13) (seventh-stem 12) (ν 13) (σ 12)
    (third-stem-at-one 13) (seventh-stem-at-one 12)

  abstract
    null : ∣ ν 13 ∘∙ σ 12 ∣₂ ≡ 1π' 28
    null = sym (Post.natural 21 14 11 (ν 7) 6 ∣ σ 6 ∣₂)
      ∙ cong (fst (iterate 21 11 6)) (NullHopf.other-order MarkedNullHopf.full)
      ∙ pres1 (snd (iterate 21 11 6))

abstract
  zero : (x : π' 28 (S₊∙ 21)) → isInKer Eleven.Current.attaching x
  zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 7 12 g (S₊∙ 11)
        post = π'∘∙Hom 27 (σ 2)
        h = cong (fst pre) NullHopf.at-eleven ∙ cong ∣_∣₂ (∘∙-assoc (σ 2) (ν 13) g)
          ∙ cong (fst post) (Product.vanishes null (ν 13) g) ∙ pres1 (snd post)
    in cong (fst pre) (sym TenthDetection.Whitehead.eleven)
      ∙ homPresℤ· pre NullHopf.s₁₁ (pos 3)
      ∙ cong (pos 3 ℤ[ π'Gr 27 (S₊∙ 11) ]·_) h ∙ rUnitℤ· _ (pos 3)

  injective : isInjective E₁₁
  injective = Eleven.mono (3 , refl) (2 , refl) zero
