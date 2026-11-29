{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedMarkedComparison where

-- Normalize the equator homotopy and read the resulting marked cone
-- while every section type is still a neutral parameter.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp.Base using (Susp)
open import Hopf.Cochains.SuspensionDescent using (constantFunction)
open import Hopf.Homotopy.RetractHomotopyNormalization using (UniformLoops; prescribeConstants)
import Hopf.Cochains.MarkedSuspension as Marked

abstract
  normalizedStage : {ℓ ℓZ : Level}
    (L R B : Type ℓ) (Z : Type ℓZ) (P Q LoopType : Type ℓ)
    (lb : L → B) (rb : R → B)
    (before : Marked.Marked.Marks lb rb Z P)
    (after : Marked.Marked.Marks lb rb Z Q)
    (a : P → Q)
    (ends : (p : P) → Marked.Marked.reference before p ≡
      Marked.Marked.reference after (a p))
    (decision : Z ⊎ (Z → Empty.⊥))
    (loops : UniformLoops Q LoopType) (e : (Z → Q) ≃ B)
    (tail : (t : Z → P) → Marked.Marked.equator before t ≡
      Marked.Marked.equator after (a ∘ t))
    (g : Susp Z → P) →
    Marked.Marked.readMarks lb rb before g ≡
      Marked.Marked.readMarks lb rb after (a ∘ g)
  normalizedStage L R B Z P Q LoopType lb rb before after a ends
    decision loops e tail g =
    Compared.Homotopy.stageNatural (fst corrected) (snd corrected) g
    where
    module M = Marked.Marked lb rb
    module Compared = M.Comparison before after a ends

    corrected : Σ ((t : Z → P) → M.equator before t ≡ M.equator after (a ∘ t))
      (λ w → (p : P) → w (constantFunction p) ≡ Compared.prescribed p)
    corrected = prescribeConstants decision loops e (M.equator before)
      (λ t → M.equator after (a ∘ t)) tail Compared.prescribed
