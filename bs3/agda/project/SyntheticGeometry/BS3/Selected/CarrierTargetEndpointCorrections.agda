{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierTargetEndpointCorrections where

-- The same global endpoint calibration serves both poles. Its chosen
-- complete target-reader comparison must agree on the two fixed edges.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetComparison as North
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetComparison as South
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import Cubical.HITs.Susp as Susp

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module N = North.Reading input A B e k using (projection)
    module S = South.Reading input A B e k using (projection)

  private
    north = Image.Reading.At.north input A B e k Susp.north
    south = Image.Reading.At.south input A B e k Susp.north

  top-path = (refl ∙ refl) ∙ north
  bottom-path = (refl ∙ refl) ∙ south
  north-top : top-path ≡ top-path
  north-top = cong (cong (λ frame → frame T.top)) N.projection
  south-top : top-path ≡ top-path
  south-top = cong (cong (λ frame → frame T.top)) S.projection
  north-bottom : bottom-path ≡ bottom-path
  north-bottom = cong (cong (λ frame → frame T.bottom)) N.projection
  south-bottom : bottom-path ≡ bottom-path
  south-bottom = cong (cong (λ frame → frame T.bottom)) S.projection
