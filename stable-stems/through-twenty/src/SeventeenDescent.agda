{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenDescent where

-- The extra class on S¹⁵ has James invariant η³. Each stable
-- class lifts uniquely through the kernel of this invariant.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import SeventeenRimColumns using (module Fourteen)
open import SeventeenSecondParity using (module L)
open import SeventeenUpperPassage using (line)
open import SeventeenUnstable using (Five; A₁₅; from-fifteen; low)
open import SeventeenMarked using (Four; stable)
import SeventeenUnstable as Upper
import SeventeenFifteenMono as Mono
import JamesGap
open IsGroupHom

module Fifteen = Upper.With Mono.injective using (lower; reads-low; stabilizes-low)
module Thirteen = JamesGap.At 11 27 using (E; injective; onto)
module Twelve = JamesGap.At 10 26 using (E; onto)
module Gap = JamesGap.At 12 28 using (injective)
A₁₃ = π'Gr 29 (S₊∙ 13)
A₁₄ = π'Gr 30 (S₊∙ 14)
E₁₄ = Fourteen.E
E₁₃ = Thirteen.E
E₁₂ = Twelve.E
from-fourteen = compGroupHom E₁₄ from-fifteen

thirty-two-fifteen : GroupEquiv Five A₁₅
thirty-two-fifteen = Fifteen.lower

abstract
  mono : isInjective E₁₄
  mono = Gap.injective (9 , refl) (8 , refl) (fourth-stem 21)

  injective : isInjective from-fourteen
  injective x t = mono x (Mono.injective _ (low _ t (kerGroup≡ L.scale (Fourteen.suspends x))))

  onto : isSurjective from-fourteen
  onto y =
    let v = invEq (fst (stable 0)) y
        t = secEq (fst (stable 0)) y
        a = fst (fst thirty-two-fifteen) (fzero , v)
        h = cong fst (Fifteen.reads-low (fzero , v) ∙ pres1 (snd line))
    in T.map (λ { (x , q) → x , cong (fst from-fifteen) q
      ∙ Fifteen.stabilizes-low (fzero , v) ∙ t }) (Fourteen.exact a h)

  lower : isInjective E₁₃
  lower = Thirteen.injective (7 , refl) (6 , refl) (fifth-stem 18)

  cover : isSurjective E₁₃
  cover = Thirteen.onto (8 , refl) (7 , refl) (fourth-stem 19)

  twelve : isSurjective E₁₂
  twelve = Twelve.onto (6 , refl) (5 , refl) (fifth-stem 16)

fourteen = BijectionIsoToGroupEquiv (bijIso from-fourteen injective onto)
thirteen = BijectionIsoToGroupEquiv (bijIso E₁₃ lower cover)

thirty-one-fourteen : GroupEquiv Four A₁₄
thirty-one-fourteen = compGroupEquiv (stable 0) (invGroupEquiv fourteen)

thirty-thirteen : GroupEquiv Four A₁₃
thirty-thirteen = compGroupEquiv thirty-one-fourteen (invGroupEquiv thirteen)

abstract
  suspends-thirteen : (v : fst Four) →
    fst E₁₃ (fst (fst thirty-thirteen) v) ≡ fst (fst thirty-one-fourteen) v
  suspends-thirteen v = secEq (fst thirteen) _

  stabilizes : (v : fst Four) →
    fst from-fourteen (fst (fst thirty-one-fourteen) v) ≡ fst (fst (stable 0)) v
  stabilizes v = secEq (fst fourteen) _

  suspends-fourteen : (v : fst Four) →
    fst E₁₄ (fst (fst thirty-one-fourteen) v) ≡ fst (fst thirty-two-fifteen) (fzero , v)
  suspends-fourteen v =
    let a = fst (fst thirty-two-fifteen) (fzero , v)
        h = cong fst (Fifteen.reads-low (fzero , v) ∙ pres1 (snd line))
    in T.rec (ST.squash₂ _ _) (λ { (x , q) →
      cong (fst E₁₄) (isInjective→isMono from-fourteen injective
        {x = fst (fst thirty-one-fourteen) v} {y = x} (stabilizes v
          ∙ sym (cong (fst from-fifteen) q ∙ Fifteen.stabilizes-low (fzero , v)))) ∙ q })
      (Fourteen.exact a h)
