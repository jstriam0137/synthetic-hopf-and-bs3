{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCompositeHomotopyThroughThree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.GeometricCompositeHeadLift as Head
import HopfInvariantOne.Geometry.GeometricCompositeHomotopyAdvance as Step
import HopfInvariantOne.Geometry.GeometricFourCompositeRows as Composite

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    m = suc b
    module Base = Build.Window m w room using (a)
    module T = Stages.Window m w room using (Tower)
  module On (t : T.Tower 6 (S₊∙ (Base.a 6))) where
    private
      module A = Composite.Window.On b w room range t using (module Selected; module Chosen)
      module Root = Head.Window.At m w room 4 t range using (module Start)
      module S₁ = Step.Window.At m w room {h = 3} {X = S₊∙ (Base.a 6)} t using (Choices; choose; module From; module P)
      module S₂ = Step.Window.At m w room {h = 2} (t .snd) using (Choices; choose; module From)
      module S₃ = Step.Window.At m w room {h = 1} (t .snd .snd) using (Choices; choose; module From)
    module Selected (data-b : A.Selected.Comparison.Comparison) where
      private
        module C = A.Chosen data-b using (head; module M₀; module M₁; module M₂; module M₃; module Law₁; module Law₂; module Law₃)
        module Start = Root.Start (data-b .fst) (data-b .snd .fst) using (H₀; module Full)
      Choices = S₁.Choices × (S₂.Choices × S₃.Choices)
      choose : PT.∥ Choices ∥₁
      choose = PT.map2 _,_ S₁.choose (PT.map2 _,_ S₂.choose S₃.choose)
      module With (κ : Choices) where
        module First = Start.Full C.M₀.c C.head using (identity)
        H₀ = Start.H₀
        private module O = Head.Window.R.O m w room using (module Map)
        module Second = S₁.From (κ .fst) C.M₁.c C.M₀.c H₀ C.Law₁.commutes
          (λ r i x → First.identity r i (O.Map.at S₁.P.d r i .fst x)) using (H₁; identity; on-boundaries)
        module Third = S₂.From (κ .snd .fst) C.M₂.c C.M₁.c Second.H₁ C.Law₂.commutes Second.on-boundaries using (H₁; identity; on-boundaries)
        module Fourth = S₃.From (κ .snd .snd) C.M₃.c C.M₂.c Third.H₁ C.Law₃.commutes Third.on-boundaries using (H₁; identity; on-boundaries)
