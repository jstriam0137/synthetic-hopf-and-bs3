{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFinalTrial where

-- Construct a trial for a prescribed third-row comparison.
-- Any section with zero score works for every compatible extension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import ProbeWideMark using (to-U; character)

open import TowerProbeEquations using (module C)
import ProbeEarlyPair
import MarkedSectionComparison
import ProbeWideSelect
import MarkedPartialLift
import ProbeCommonBase
import ProbeCommonTrial

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open ProbeCommonBase.Over tower using (Common)
  open ProbeEarlyPair.Over tower using (module Side)
  module With (u : Common) (v : Realization) where
    open ProbeCommonBase.Over.At tower u using (g; z)
    module V = ProbeCommonTrial.Over.At.Side tower u v
      using (module I; module V; module A; OK; f; bit; module For)
    open V using (f; bit; OK)
    module A = V.A
    open V.I using (Full)
    module S = MarkedSectionComparison.At.Given.Side to-U character g z
      (fst (snd (snd u))) (snd (snd (snd u))) A.q f
      using (Row; module With; module S; ref; section; Choice)
    module F = S.S
    h : U⁺ →∙ Y
    h = f ∘∙ g
    Extension : Full → Type
    Extension a = Σ[ e ∈ A.Observation ] A.Agreement a e

    module Given (p : OK) where
      private
        module M = MarkedPartialLift.Over.On X₃ o₃ ready presented v U⁺ Reading.character
          (coHomFun∙ 60 Reading.project C.augmented) (coHomFun∙ 63 Reading.project C.a) Reading.marked
          using (Good; module Along)
        module L = M.Along g (snd (snd (snd p))) (fst (snd p)) (fst (snd (snd p)))
          using (marked-reference; reference; over)
        abstract
          apply : h ≡ L.reference
          apply = V.V.applied g bit
          null : T.∥ F.Null ∥₁
          null = T.map (λ { ((j , _) , e) → F.extract j (e ∙ sym apply) }) L.over
          last : F.Null → Side.Fifth v h
          last t = cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = fst (v (5 , tt)) ∘∙ h}
            {g∙ = const∙ _ _} (isHomogeneousEM {G = ℤ/2} 63)
            (funExt λ s i → t s i (5 , tt)))
      abstract
        fifth : Side.Fifth v h
        fifth = T.rec (squash₂ ∣ fst (v (5 , tt)) ∘∙ h ∣₂ (0ₕ∙ 63)) last null
        clear : Side.Bit v h
        clear = snd (snd (subst M.Good (sym apply) L.marked-reference))
        obtain : (r : S.Row) → T.∥ S.With.Chosen r ∥₁
        obtain r = S.With.Live.obtain r ProbeWideSelect.source ProbeWideSelect.live null
        good : (s : F.Section) → M.Good (A.projection ∘∙ F.map s)
        good s = subst M.Good (sym (F.over s ∙ apply)) L.marked-reference

      trial : (a : Full) → Extension a → S.Choice → V.For.Trial a
      trial a e b = b , good (S.section b) , e
