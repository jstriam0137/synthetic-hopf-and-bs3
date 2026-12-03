{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ReaderIteratedTransposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
import HopfInvariantOne.Geometry.IteratedConeRelativeScore as Score
import HopfInvariantOne.Geometry.ModTwoLoopCoordinateTransposition as Mod
import HopfInvariantOne.Geometry.LoopTranspositionNaturality as Swap

private
  K = EM∙ ℤ/2
  TrivialSwap : Pointed₀ → Type₀
  TrivialSwap P = Swap.swap P ≡ idfun∙ (Ω (Ω P))

  -- Keep the coefficient identification as a path so that it descends one
  -- EM degree whenever the cone and its coefficient are looped together.
  erases : {P : Pointed₀} (r d : ℕ) (e : P ≡ K (2 + (r + d))) {A B : Pointed₀}
    (f : A →∙ B) (u : fiber∙ f →∙ Ω P) → Score.signed r f u ≡ Score.shift r f u
  erases zero d e f u = refl
  erases {P} (suc r) d e f u =
    erases r d (cong Ω e ∙ sym (EM≃ΩEM+1∙ (2 + (r + d)))) (Ω→ f) (Score.Step.signed f u)
    ∙ cong (Score.shift r (Ω→ f))
        (cong (_∘∙ Score.Step.shift f u) (subst TrivialSwap (sym e) (Mod.At.transpose (suc (r + d))))
         ∙ ∘∙-idʳ (Score.Step.shift f u))

-- Iteration uses the actual counit and the original relative loop of f.
-- Every coordinate transposition disappears for mod-two EM coefficients.
abstract
  computes-at : {P : Pointed₀} (r d : ℕ) (e : P ≡ K (2 + (r + d)))
    {A B : Pointed₀} (f : A →∙ B) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P) →
    Score.At.score f q h r ≡ Score.shift r f (Score.At.score f q h 0)
  computes-at r d e f q h = Score.computes r f q h ∙ erases r d e f (Score.At.score f q h 0)

  computes : (r d : ℕ) {A B : Pointed₀} (f : A →∙ B) (q : B →∙ K (2 + (r + d)))
    (h : q ∘∙ f ≡ const∙ A (K (2 + (r + d)))) →
    Score.At.score f q h r ≡ Score.shift r f (Score.At.score f q h 0)
  computes r d f q h = computes-at r d refl f q h
