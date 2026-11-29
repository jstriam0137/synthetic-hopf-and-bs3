{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierOutgoingSolutions where

-- One Bool-indexed pair of derived common gauges. Each is chosen by the
-- exact outgoing solver against its pole's complete target-reader path.
-- No fixed circle/native mark, map, cap, or raw panel is changed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierNorthOutgoingSolution as North
import SyntheticGeometry.BS3.Selected.CarrierSouthOutgoingSolution as South

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Common.CircleSource input
  module Target = Common.Common input A B e
  module M = Image.Reading input A B e k using (f)
  module I = Induced.Reading input A B e k using (reads)

  pole : Bool → Interval
  pole true = S.north
  pole false = S.south
  first : (b : Bool)
    → cong Target.map (Source.C.leg b) ≡ cong M.f (Source.P.leg (pole b))
  first true = cong (cong M.f) (Source.Existing.leg-mark true)
  first false = cong (cong M.f) (Source.Existing.leg-mark false)
  last : (b : Bool) → cong M.f (Source.P.leg (pole b)) ≡ Target.leg b
  last true = I.reads S.north
  last false = I.reads S.south
  gauge : (b : Bool) → first b ∙ last b ≡ Target.reads b
  gauge true = North.Reading.gauge input A B e k
  gauge false = South.Reading.gauge input A B e k
