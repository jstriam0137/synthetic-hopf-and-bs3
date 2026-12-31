{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenSource where

-- The two Hopf products above the sixteenth stem determine
-- the kernels of the relevant projections. In particular 2κν = 0
-- on the sphere forces zero already at filtration four.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import BinaryTowerLES using (V; module Op)
open import StableTower
open import HopfWitnesses using
  (ν₆₀; nu60; η₆₂; eta62; eta62-bound; eta62-witness; σ₄₆; σ₅₃; η₆₀; sigma46; sigma53; suspended)
import StableTimeline
import StableHopfReadings
import FourteenDepth
import EtaStarAxis
import KappaNuAxis
import KappaNuStable as K
import SixteenSurvival
import SixteenEstimate
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₀; o₄; module B₄; h₁)
  open SixteenSurvival.Over t using (Product)
  open SixteenEstimate.Over t using (module A)
  module E = EtaStarAxis.Over t σ₄₆ σ₅₃ η₆₀ sigma46 sigma53 suspended K.two
    using (represent; down; Detected)
  private
    module B = StableHopfReadings.Over.KappaNu t ν₆₀ using (lifts; module A)
    module C = StableHopfReadings.Over.StarEta t η₆₂ using (lifts)
    module H = KappaNuAxis.Over t using (f₄; survives; mono₄)
    module Y = Op (V 62 X₀) using (twice)
    q = B₄.proj 62
  abstract
    source : A.A.Source
    source = T.rec T.squash₁ (λ { (u , nz) → T.map
      (λ { (v , live , e) → v , live , H.mono₄ _ (cong (fst H.f₄) (pres· (snd q) ∣ v ∣₂ ∣ v ∣₂)
        ∙ pres· (snd H.f₄) (fst q ∣ v ∣₂) (fst q ∣ v ∣₂) ∙ cong Y.twice
          (cong (λ w → fst H.f₄ ∣ w ∣₂) e ∙ K.Over.read-nu t u (H.survives u nz))
        ∙ K.period) }) (B.lifts nu60 u nz) }) (FourteenDepth.Over.hit t K.odd)

    product : Product
    product = T.rec T.squash₁ (λ { (v , nz , _) → T.map
      (λ { (u , p , _) → u , p }) (C.lifts eta62 v nz) }) E.represent

    missing : A.M.Missing
    missing = A.S.obstruction η₆₂ eta62-bound source eta62-witness
