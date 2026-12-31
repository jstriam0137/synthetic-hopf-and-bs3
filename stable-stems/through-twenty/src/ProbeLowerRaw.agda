{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerRaw where

-- A representative of the lower tracks need only be realized
-- up to homotopy. This lets us keep the base k fixed throughout.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
import TwentyRelativeStage as Stage

open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import TowerProbeEquations using () renaming (module C to G₀)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
open import ProbeContext using (U⁺)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  Raw : Realization → Input → Type
  Raw v a = Σ[ g ∈ (U⁺ →∙ Y) ] Low g v × Pin g × (first g ≡ base a)
  Cut : (U⁺ →∙ Y) → Type
  Cut g = (x : typ U⁺) → fst (first g x) ≡ fst k x
  abstract
    connected : isConnected 43 (typ Y)
    connected = Stage.At.W.E.connected false X₃ o₃ ready presented
    point : (g : typ U⁺ → typ Y) → T.∥ g (pt U⁺) ≡ pt Y ∥₁
    point g = inhabited (isConnectedPath 1 (isConnectedSubtr 2 41 connected) _ _)
    place : (v : Realization) (g : U⁺ →∙ Y) → Low g v → Pin g → Cut g → Σ[ a ∈ Input ] Raw v a
    place v g l r e = a , g , l , r , path
      where
      a : Input
      a x = transport (cong Middle (e x)) (snd (first g x))
      path : first g ≡ base a
      path i x = e x i , transport-filler (cong Middle (e x)) (snd (first g x)) i
