{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentFiniteSecondPage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropIsContr)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.SixForwardBarRows as Bar
import HopfInvariantOne.Geometry.FiniteSecondMilnorRead as Read
import HopfInvariantOne.Geometry.FiniteSecondMilnorReadInjection as Compare
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift

private
  contract : {A B : AbGroup ℓ-zero} (f : AbGroupHom A B) → isInjective f → isContr (B .fst) → isContr (A .fst)
  contract {A} f inj small = AbGroupStr.0g (A .snd) , λ x → sym (inj x (isContr→isProp small _ _))

module At (b w : ℕ) (room : w ≤ suc b) (range : Grading.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    X = S₊∙ (Build.Window.a (suc b) w room 6)
  module On (tower : T.Tower 6 X) where
    private
      module D = Read.Window.On b w room range tower using (Page; module Chosen)
      module Choices = Bar.Window.On.Comparison b w room range tower using (Comparison; comparison)
      module S = Six.Window.Selected (suc b) w room tower using (actual)
      module L = Real.SixLayerRealization S.actual using (lateTower)
    -- This is the source of the geometric secondary differential on
    -- the late window. Its middle group is the original second layer.
    Page : ℕ → AbGroup ℓ-zero
    Page n = Shift.Window.Differential.SH.Homology L.lateTower n
    module In (t : ℕ) (ok : t ≤ w) where
      private
        module Chosen (c : Choices.Comparison) where
          collapse : isContr (BG.CohomologyPositive t 1 .fst) → isContr (D.Page t .fst)
          collapse = contract {A = D.Page t} {B = BG.CohomologyPositive t 1} (D.Chosen.read c t ok)
            (Compare.Window.On.Chosen.injective b w room range tower c t ok)
      abstract
        by-injection : isContr (BG.CohomologyPositive t 1 .fst) → isContr (Page (suc b + t) .fst)
        by-injection h = PT.rec isPropIsContr (λ c → Chosen.collapse c h) Choices.comparison
      regraded : (n : ℕ) → suc b + t ≡ n → isContr (BG.CohomologyPositive t 1 .fst) → isContr (Page n .fst)
      regraded n eq h = subst (λ q → isContr (Page q .fst)) eq (by-injection h)
