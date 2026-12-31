{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenEtaDeath where

-- [ι₁₅,ι₁₅]η₂₉ = 0. In particular E : π₃₀(S¹⁵) → π₃₁(S¹⁶)
-- is injective. This requires neither stable-stem vanishing nor HIO.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import StablePrecomposition using (module StableRight)
open import WhiteheadHalfFifteen using (representative; half; twice)
import NineKernel
open IsGroupHom

module Column = NineKernel.James.Degree 13 28 using (E; attaching; preimage)
open Column public using (attaching; E)

abstract
  zero : (x : π' 30 (S₊∙ 29)) → isInKer attaching x
  zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    let pre = StableRight.precompose 1 26 g (S₊∙ 15)
        post = π'∘∙Hom 29 representative
        v = ST.∣ g ∣₂
    in cong (fst pre) (sym twice) ∙ homPresℤ· pre half (pos 2)
      ∙ sym (homPresℤ· post v (pos 2))
      ∙ cong (fst post) (Chart.period 1 _ (first 26) v) ∙ pres1 (snd post)

  injective : isInjective E
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Column.preimage (13 , refl) (12 , refl) x p)
