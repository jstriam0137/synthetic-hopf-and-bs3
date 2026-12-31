{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFifteenMono where

-- The half of W₁₅ factors through a map in stem seven.
-- Every class in the third stem annihilates this inner factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import LowProducts using (module StableRight; ν)
open import WhiteheadHalfFifteen using (outer; inner; half; twice; factors)
open import SuspensionComposition using (iterate; module Post)
import NineKernel
import CyclicComposition
import MarkedNullHopf
open ST using (∣_∣₂)
open IsGroupHom

module Column = NineKernel.James.Degree 13 30 using (E; attaching; preimage)
open Column public using (attaching; E)
private
  module Product = CyclicComposition.At 3 24 (S₊∙ 22) 238 22
    (seventh-stem 13) (third-stem 24) (σ 13) (ν 24)
    (seventh-stem-at-one 13) (third-stem-at-one 24) using (vanishes)

  abstract
    null : ∣ σ 13 ∘∙ ν 24 ∣₂ ≡ 1π' 32
    null = sym (Post.natural 21 18 11 (σ 3) 10 ∣ ν 14 ∣₂)
      ∙ cong (fst (iterate 21 11 10)) MarkedNullHopf.full ∙ pres1 (snd (iterate 21 11 10))

abstract
  zero : (x : π' 32 (S₊∙ 29)) → isInKer attaching x
  zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 3 24 g (S₊∙ 15)
        post = π'∘∙Hom 31 outer
        h = cong (fst pre) (sym factors) ∙ cong ∣_∣₂ (∘∙-assoc outer inner g)
          ∙ cong (fst post) (Product.vanishes null inner g) ∙ pres1 (snd post)
    in cong (fst pre) (sym twice) ∙ homPresℤ· pre half (pos 2)
      ∙ cong (pos 2 ℤ[ π'Gr 31 (S₊∙ 15) ]·_) h ∙ rUnitℤ· _ (pos 2)

  injective : isInjective E
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Column.preimage (11 , refl) (10 , refl) x p)
