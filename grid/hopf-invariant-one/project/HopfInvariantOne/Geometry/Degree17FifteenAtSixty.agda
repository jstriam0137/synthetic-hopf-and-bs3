{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17FifteenAtSixty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.HSpaceFirstLineWitness as Hopf
import HopfInvariantOne.Geometry.FirstLineWitnessDegrees as Degrees
import HopfInvariantOne.Geometry.SphericalInitialLifts as Lifts
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.SphereFiveFirstLineSurvivor as Page

-- A proposed H-space on the first excluded sphere forces an actual
-- nonzero d₂-surviving class on this finite tower for S⁶⁰.
module At (hs : HSpace (S₊∙ 15)) (r : Five.At.Stage.R.RealizationData 59) where
  private
    module H = Hopf.HopfMap 14 hs 40 using (chosen)
    f = H.chosen .fst
    j₁₆ : Fin 5
    j₁₆ = fsuc (fsuc (fsuc (fsuc fzero)))
    module G = Five.At.Stage.R.Chosen 59 r using (module S)
    module P = Page.At 58 j₁₆ 70 (15 , refl) (Degrees.Parameters.bound 14 40) f r using (module In)
    module L = Lifts.Initial.Other 58 74 (λ p → znots (cong (_∸ 60) p)) f using (lift)
  module In {V W U : Pointed₀} (a : V →∙ G.S.next) (b : W →∙ V) (c : U →∙ W) where
    private module T = P.In a b c using (NonzeroSurvivor; survivor)
    survivor : PT.∥ T.NonzeroSurvivor ∥₁
    survivor = T.survivor (H.chosen .snd) L.lift
