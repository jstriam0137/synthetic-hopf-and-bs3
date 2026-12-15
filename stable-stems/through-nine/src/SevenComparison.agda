{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenComparison where

-- The ordered-pair map kills the suspension unit. Its quadratic
-- integral class is determined by the two-letter cup calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base using (coHomK)
open import SevenRestriction using (encode; one; u; letter; module Extend)
import JamesCupLift
import JamesWordClasses
import SevenColumnsTest as Test
import SevenColumns as Columns

private
  module Cup = JamesCupLift.At 4
  module W = JamesWordClasses.At 4
open Cup public using (James)

Agreement : James → Type₁
Agreement h = (h ∘∙ toSuspPointed (S₊∙ 6) ≡ const∙ (S₊∙ 6) (Ω (S₊∙ 13))) ×
  ((A : AbGroup ℓ-zero) → isEmbedding (Extend.compare A 17 (fst h)))

private
  abstract
    along : {X Y : Type₀} (e : X ≃ Y) (f : X → coHomK 12) (g : Y → coHomK 12) →
      S.∣ f ∘ invEq e ∣₂ ≡ S.∣ g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∘ fst e ∣₂
    along e f g p = cong S.∣_∣₂ (funExt λ x → cong f (sym (retEq e x)))
      ∙ cong (S.map (_∘ fst e)) p

    pulls : (h : James) → Cup.Agreement encode u h →
      S.∣ u ∘ fst h ∣₂ ≡ S.∣ W.quadratic ∘ fst encode ∣₂
    pulls h p = along encode (u ∘ fst h) W.quadratic
      (Test.two (u ∘ fst h ∘ invEq encode) W.quadratic
        (λ x y → snd p x y ∙ sym (W.two x y)))

    compare : (h : James) → Cup.Agreement encode u h → Agreement h
    compare h p = fst p , Columns.On.embedding h (pulls h p)

abstract
  extension : PT.∥ Σ[ h ∈ James ] Agreement h ∥₁
  extension = PT.map (λ { (h , p) → h , compare h p })
    (Cup.extension encode one u letter)
