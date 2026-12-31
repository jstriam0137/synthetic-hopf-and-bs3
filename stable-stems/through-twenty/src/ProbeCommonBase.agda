{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCommonBase where

-- A common class and a measured nullhomotopy on the smaller fibre
-- suffice to match fifth-stage labels. The actual lifts may vary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (to-U; character)
open import ThreeCellNormalized using (D)
import TwentyRelativeCoordinates
import PartialFifthOperation as Partial
import ProbeReferenceLabel
import ProbePartialReference as Ref
import MarkedSectionComparison

open import ProbeContext using (U⁺; NullTrack)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)
  open TwentyRelativeCoordinates.Over false X₃ o₃ ready presented using (t)
  Common : Type
  Common = Σ[ g ∈ (U⁺ →∙ Y) ] Σ[ z ∈ (Y →∙ K 60) ]
    ((b : fst (H Y 59)) → fst character (coHomFun∙ 59 (g ∘∙ to-U) b) ≡ false)
      × NullTrack (fst (z ∘∙ (g ∘∙ to-U)))

  module At (u : Common) where
    g : U⁺ →∙ Y
    g = fst u
    z : Y →∙ K 60
    z = fst (snd u)
    module Side (v : Realization) where
      module A = Partial.Over false X₃ o₃ ready presented v
        using (q; projection; ι; Observation; Agreement; extend)
      open Partial.Over.A false X₃ o₃ ready presented v public using () renaming (Observation to Full)
      module L = Ref.On.Over c reads X₃ o₃ ready presented v using (Good)
      module Selection (f : Y →∙ Y) = MarkedSectionComparison.At.Given.Side to-U character g z
        (fst (snd (snd u))) (snd (snd (snd u))) A.q f using (Choice; ref; section; module S; obtain)
      module For (f : Y →∙ Y) (a : Full) where
        module B = ProbeReferenceLabel.On.Over.For c reads X₃ o₃ ready presented v a using (Trial; label)
        open Selection f using (Choice; ref)
        Trial : Type
        Trial = Σ[ l ∈ Choice ] L.Good (A.projection ∘∙ ref l) ×
          (Σ[ e ∈ A.Observation ] A.Agreement a e)
        trial : Trial → B.Trial
        trial (l , w , e) = e , ref l , w
        label : Trial → fst (H D 63)
        label b = B.label (trial b)
