{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeCoordinates where

-- Identify the four consecutive mod-2 coordinates with the degree-60 class
-- and its first three Steenrod squares, and record the integral coordinate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List using (_∷_; [])
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import Cubical.Relation.Nullary using (¬_)
open import SteenrodChains using (_#_)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import StableProfiles using (P2; P3; R3)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module J)
import TwentyRelativeLow as Low
import TwentyRelativeRestriction as Base
import BinaryLineKernel
open IsGroupHom
open ST using (∣_∣₂)

private
  module A = At J.L
  abstract
    m₀ : J.term 17 (5 # []) ≡ J.fundamental 5
    m₀ = A.R.faithful _ _ _ (J.C.actual 17 (5 # []) refl)

    m₁ : J.term 18 (5 # (1 ∷ [])) ≡ SqRed⁺ 60 1 (J.fundamental 5)
    m₁ = A.R.faithful _ _ _ (J.C.actual 18 (5 # (1 ∷ [])) refl
      ∙ sym (A.R.word-agrees 60 (1 ∷ []) (J.fundamental 5)))

    m₂ : J.term 19 (5 # (2 ∷ [])) ≡ SqRed⁺ 60 2 (J.fundamental 5)
    m₂ = A.R.faithful _ _ _ (J.C.actual 19 (5 # (2 ∷ [])) refl
      ∙ sym (A.R.word-agrees 60 (2 ∷ []) (J.fundamental 5)))

    m₃ : J.term 20 (5 # (3 ∷ [])) ≡ SqRed⁺ 60 3 (J.fundamental 5)
    m₃ = A.R.faithful _ _ _ (J.C.actual 20 (5 # (3 ∷ [])) refl
      ∙ sym (A.R.word-agrees 60 (3 ∷ []) (J.fundamental 5)))

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module C = On l X o

  m : C.next →∙ K 60
  m = C.m ∘∙ (C.p ∘∙ C.projection)
  t : C.next →∙ K 63
  t = I.s ∘∙ (C.q ∘∙ C.projection)

  abstract
    bottom : (Base.Over.Bottom.point l X o ready presented) ≡ ∣ m ∣₂
    bottom = cong (λ z → fst (Base.Over.Bottom.restriction l X o ready presented) (fst (Base.Over.Bottom.old l X o ready presented) z)) m₀
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl)

    middle : (Base.Over.Middle.point l X o ready presented) ≡ SqRed⁺ 60 1 ∣ m ∣₂
    middle = cong (λ z → fst (Base.Over.Middle.restriction l X o ready presented) (fst (Base.Over.Middle.old l X o ready presented) z)) m₁
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl)

    second : (Base.Over.Second.point l X o ready presented) ≡ SqRed⁺ 60 2 ∣ m ∣₂
    second = cong (λ z → fst (Base.Over.Second.restriction l X o ready presented) (fst (Base.Over.Second.old l X o ready presented) z)) m₂
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl)

    top : (Base.Over.End.point l X o ready presented) ≡ SqRed⁺ 60 3 ∣ m ∣₂
    top = cong (λ z → fst (Base.Over.End.restriction l X o ready presented) (fst (Base.Over.End.old l X o ready presented) z)) m₃
      ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

    integral : Base.Over.integral l X o ready presented ≡ ∣ t ∣₂
    integral = cong ∣_∣₂ (∘∙-assoc I.s C.q C.projection)

  module OverMap (Y : Pointed₀) (h : Y →∙ C.next) where
    private
      module N = BinaryLineKernel.At (H C.next 61) (At.red-two C.next 61) (Base.Over.Middle.point l X o ready presented)
        using (detects; line; on)

    module Given (v : Base.Over.A.Realization l X o ready presented) where
      module W = Low.Over.Given l X o ready presented v using (a₃; third)
      abstract
        closed : ¬ (coHomFun∙ 61 h (SqRed⁺ 60 1 ∣ m ∣₂) ≡ 0ₕ∙ 61) →
          coHomFun∙ 61 h W.a₃ ≡ 0ₕ∙ 61 → W.a₃ ≡ 0ₕ∙ 61
        closed nz = N.detects (coHomHom∙ 61 h)
          (λ e → nz (cong (coHomFun∙ 61 h) (sym middle) ∙ e))
          W.a₃ (W.third N.line N.on)
