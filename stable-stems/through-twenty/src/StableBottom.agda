{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableBottom where

-- The lowest axis is a string of Sq¹'s. Read it on the repeated
-- degree-two lifts of the identity map of S⁴⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fzero)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import AdamsTerms using (H)
open import StableProfiles
open import AdamsExtension using (Stage)
open import StableAugmentation using (module Origin)
open import StableTower
open import AdamsDoubleReadout using (module Component; module At)

private module Test = At 44 using (module Move; Hit)
abstract
  hit₀ : (t : T₀) → Test.Hit Origin.X Origin.S.generator
  hit₀ t = T.∣ idfun∙ Origin.X , (λ e → Origin.S.nonzero
    (sym (Exact.Functor.identity ℤ/2 46 Origin.X Origin.S.generator) ∙ e)) ∣₁

private module Read₁ (s : Stage 32 45 P0 P0 R0) (v : Step₁.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₁.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P0 45 (fst s) o (Step₁.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P0 45 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₁.M.B.boundary s fzero)
      (Step₁.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₁.M.B.E.L s) 47)) _)

abstract
  hit₁ : (t : T₁) → Test.Hit (fst (x₁ t)) ST.∣ fst (snd (x₁ t)) fzero ∣₂
  hit₁ t = Read₁.carry (x₀ (fst t)) (snd t) (hit₀ (fst t))

private module Read₂ (s : Stage 32 44 P0 P1 R1) (v : Step₂.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₂.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P1 44 (fst s) o (Step₂.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P1 44 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₂.M.B.boundary s fzero)
      (Step₂.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₂.M.B.E.L s) 47)) _)

abstract
  hit₂ : (t : T₂) → Test.Hit (fst (x₂ t)) ST.∣ fst (snd (x₂ t)) fzero ∣₂
  hit₂ t = Read₂.carry (x₁ (fst t)) (snd t) (hit₁ (fst t))

private module Read₃ (s : Stage 32 43 P1 P2 R2) (v : Step₃.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₃.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P2 43 (fst s) o (Step₃.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P2 43 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₃.M.B.boundary s fzero)
      (Step₃.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₃.M.B.E.L s) 47)) _)

abstract
  hit₃ : (t : T₃) → Test.Hit (fst (x₃ t)) ST.∣ fst (snd (x₃ t)) fzero ∣₂
  hit₃ t = Read₃.carry (x₂ (fst t)) (snd t) (hit₂ (fst t))

private module Read₄ (s : Stage 32 42 P2 P3 R3) (v : Step₄.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₄.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P3 42 (fst s) o (Step₄.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P3 42 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₄.M.B.boundary s fzero)
      (Step₄.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₄.M.B.E.L s) 47)) _)

abstract
  hit₄ : (t : T₄) → Test.Hit (fst (x₄ t)) ST.∣ fst (snd (x₄ t)) fzero ∣₂
  hit₄ t = Read₄.carry (x₃ (fst t)) (snd t) (hit₃ (fst t))

private module Read₅ (s : Stage 32 41 P3 P4 R4) (v : Step₅.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₅.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P4 41 (fst s) o (Step₅.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P4 41 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₅.M.B.boundary s fzero)
      (Step₅.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₅.M.B.E.L s) 47)) _)

abstract
  hit₅ : (t : T₅) → Test.Hit (fst (x₅ t)) ST.∣ fst (snd (x₅ t)) fzero ∣₂
  hit₅ t = Read₅.carry (x₄ (fst t)) (snd t) (hit₄ (fst t))

private module Read₆ (s : Stage 32 40 P4 P5 R5) (v : Step₆.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₆.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P5 40 (fst s) o (Step₆.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P5 40 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₆.M.B.boundary s fzero)
      (Step₆.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₆.M.B.E.L s) 47)) _)

abstract
  hit₆ : (t : T₆) → Test.Hit (fst (x₆ t)) ST.∣ fst (snd (x₆ t)) fzero ∣₂
  hit₆ t = Read₆.carry (x₅ (fst t)) (snd t) (hit₅ (fst t))

private module Read₇ (s : Stage 32 39 P5 P6 R6) (v : Step₇.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₇.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P6 39 (fst s) o (Step₇.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P6 39 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₇.M.B.boundary s fzero)
      (Step₇.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₇.M.B.E.L s) 47)) _)

abstract
  hit₇ : (t : T₇) → Test.Hit (fst (x₇ t)) ST.∣ fst (snd (x₇ t)) fzero ∣₂
  hit₇ t = Read₇.carry (x₆ (fst t)) (snd t) (hit₆ (fst t))

private module Read₈ (s : Stage 32 38 P6 P7 R7) (v : Step₈.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₈.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P7 38 (fst s) o (Step₈.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P7 38 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₈.M.B.boundary s fzero)
      (Step₈.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₈.M.B.E.L s) 47)) _)

abstract
  hit₈ : (t : T₈) → Test.Hit (fst (x₈ t)) ST.∣ fst (snd (x₈ t)) fzero ∣₂
  hit₈ t = Read₈.carry (x₇ (fst t)) (snd t) (hit₇ (fst t))

private module Read₉ (s : Stage 32 37 P7 P8 R8) (v : Step₉.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₉.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P8 37 (fst s) o (Step₉.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P8 37 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₉.M.B.boundary s fzero)
      (Step₉.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₉.M.B.E.L s) 47)) _)

abstract
  hit₉ : (t : T₉) → Test.Hit (fst (x₉ t)) ST.∣ fst (snd (x₉ t)) fzero ∣₂
  hit₉ t = Read₉.carry (x₈ (fst t)) (snd t) (hit₈ (fst t))

private module Read₁₀ (s : Stage 32 36 P8 P9 R9) (v : Step₁₀.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₁₀.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P9 36 (fst s) o (Step₁₀.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P9 36 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₁₀.M.B.boundary s fzero)
      (Step₁₀.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₁₀.M.B.E.L s) 47)) _)

abstract
  hit₁₀ : (t : T₁₀) → Test.Hit (fst (x₁₀ t)) ST.∣ fst (snd (x₁₀ t)) fzero ∣₂
  hit₁₀ t = Read₁₀.carry (x₉ (fst t)) (snd t) (hit₉ (fst t))

private module Read₁₁ (s : Stage 32 35 P9 P10 R10) (v : Step₁₁.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₁₁.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P10 35 (fst s) o (Step₁₁.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P10 35 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₁₁.M.B.boundary s fzero)
      (Step₁₁.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₁₁.M.B.E.L s) 47)) _)

abstract
  hit₁₁ : (t : T₁₁) → Test.Hit (fst (x₁₁ t)) ST.∣ fst (snd (x₁₁ t)) fzero ∣₂
  hit₁₁ t = Read₁₁.carry (x₁₀ (fst t)) (snd t) (hit₁₀ (fst t))

private module Read₁₂ (s : Stage 32 34 P10 P11 R11) (v : Step₁₂.Choice s) where
  private o = fst (snd s)
  abstract
    carry : Test.Hit (fst s) ST.∣ o fzero ∣₂ → Test.Hit (Step₁₂.M.B.Y s) ST.∣ fst (v fzero) ∣₂
    carry = Test.Move.simple P11 34 (fst s) o (Step₁₂.M.B.E.fundamental s 0) ST.∣ o fzero ∣₂
      (Component.reads P11 34 (fst s) o fzero) ST.∣ fst (v fzero) ∣₂ (Step₁₂.M.B.boundary s fzero)
      (Step₁₂.M.B.incidence s v fzero) (AbGroupStr.+IdR (snd (H (Step₁₂.M.B.E.L s) 47)) _)

abstract
  hit₁₂ : (t : T₁₂) → Test.Hit (fst (x₁₂ t)) ST.∣ fst (snd (x₁₂ t)) fzero ∣₂
  hit₁₂ t = Read₁₂.carry (x₁₁ (fst t)) (snd t) (hit₁₁ (fst t))
