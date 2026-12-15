{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveFibre where

-- A degree-fifteen comparison and surjectivity one dimension up
-- suffice to make E : π₁₃(S⁴) → π₁₄(S⁵) injective.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import FiveJames using (bottom-unit)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
open import FiveFibreCore public using (James; Comparison)
import FiveFibreCore as Core
import JamesFibreComparison as Lift
import StemSeven.JamesReading as J
import MuClassification as Low

private
  σ = toSuspPointed (S₊∙ 4)
  τ = toSuspPointed (S₊∙ 8)

Agreement : James → Type₀
Agreement h = h ∘∙ J.read-word ≡ τ ∘∙ J.collapse

module On (h : James) (p : Agreement h) where
  abstract
    bottom-null : h ∘∙ σ ≡ const∙ (S₊∙ 4) (Ω (S₊∙ 9))
    bottom-null = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      cong (fst h) (sym (bottom-unit x))
      ∙ cong (λ f → fst f (P.inr x)) p ∙ snd τ)

  j = Lift.FibreLift.lift h σ bottom-null
  module L = Core.Lifted h j (λ _ → refl)
  open L public using (connected; acyclic; halves; include)

  abstract
    bottom-injective : Comparison h → isInjective include
    bottom-injective = L.bottom-injective Low.Five.source

    injective : Comparison h → isSurjective (π'∘∙Hom 13 h) → isInjective Low.Five.E₄
    injective = L.injective Low.Five.source
