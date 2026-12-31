{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSwitchView where

-- The switch adds to track 6. Early tracks and track 9 only see
-- the unit path. Normalize the third-row transport by the same unit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
import TwentyRelativeDomain

open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import RelativeTrackAction using (K₆₀)
import RelativeTrackAction as Action
import TwentyRelativeColumn as Col
import TwentyRelativeTranslation
import SimultaneousTransgression as Trans
import ProbePairedLift
import ProbeEarlyData
import ProbeStrictNormal
import ProbeUpperAlignment
import PointedResidualContract
import RelativeThirdCoordinate
import BinaryAction
import SwitchTransport

import ProbeContext

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open ProbeEarlyData.Over X₃ o₃ using (early; tag)
  open ProbeStrictNormal.Over tower using (View)
  open RelativeThirdCoordinate.Over false X₃ o₃ using (module C; m)
  open ProbeUpperAlignment.On C.F.q using (part)
  observe : typ Y → View
  observe y = early y , part y (9 , tt)
  private
    module V = Col.On.With K₆₀ Action.small ∣ idfun∙ K₆₀ ∣₂
      (cup-suspend 60 (idfun∙ K₆₀)) (cup-suspension-standard 60 ∣ idfun∙ K₆₀ ∣₂) using (v)
    open Trans.Along.At C.F.q K₆₀ 60 V.v using (w)
    module A = Action.Over C.F.q K₆₀ (λ k → snd (fst w k)) (λ i → snd (snd w i)) using (raw; left)
    open A
    abstract
      cB : isConnected 3 (typ C.B)
      cB = isConnectedSubtr 3 41 (C.connected (fst ready))
      cC : isConnected 2 (typ Y)
      cC = isConnectedSubtr 2 1 (connected-sigma 3 cB
        (λ x → isConnectedPath 3 (isConnectedSubtr 4 40 Col.E.connected) (fst C.F.q x) (pt Col.E.L)))

  module At (v : Realization) where
    open ProbePairedLift.Over.Column tower (v (3 , tt)) using (z; module K₀)
    open TwentyRelativeTranslation.Over false X₃ o₃ ready presented v using (turn)
    private
      module Change (y : typ Y) where
        module D = PointedResidualContract.Over C.projection z cB cC K₀.vanishes
          {A = typ TwentyRelativeDomain.I.Z} {Y = typ K₆₀} (λ _ → pt TwentyRelativeDomain.I.Z)
          (isConnectedSubtr 62 2 (isConnectedKn 62)) Action.connected (λ _ → fst y)
          (raw y) (λ _ → refl) (pt K₆₀) using (contract)
        abstract
          fixed : (k : typ K₆₀) → observe (raw y k) ≡ observe (raw y (pt K₆₀))
          fixed k = refl
        open SwitchTransport.On (pt K₆₀) observe (fst z) y (raw y) (left y) fixed D.contract
          public using (view; row; lift-at)
    f : Bool → Y →∙ Y
    f = BinaryAction.apply turn
    view : (b : Bool) (y : typ Y) → observe y ≡ observe (fst (f b) y)
    view false y = refl
    view true y = Change.view y (fst m y)
    row : (b : Bool) (y : typ Y) → fst z y ≡ fst z (fst (f b) y)
    row false y = refl
    row true y = Change.row y (fst m y)
    base : (b : Bool) (y : typ Y) → tag y ≡ tag (fst (f b) y)
    base false y = refl
    base true y = refl
    Witness : (b : Bool) (y : typ Y) → Type
    Witness b y = Σ[ p ∈ y ≡ fst (f b) y ] (cong observe p ≡ view b y) × (cong (fst z) p ≡ row b y)
    abstract
      agrees : (b : Bool) (y : typ Y) → fst m y ≡ pt K₆₀ → Witness b y
      agrees false y e = refl , refl , refl
      agrees true y e = Change.lift-at y (fst m y) e
