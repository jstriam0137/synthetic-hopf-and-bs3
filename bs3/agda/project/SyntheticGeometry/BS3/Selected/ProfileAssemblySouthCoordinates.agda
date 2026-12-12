{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthExplicitImageRoute as Explicit
import SyntheticGeometry.BS3.Selected.DependentReadingDataPath as Path
import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad as Frame

module At (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module H = Target.Reading input A B e k using (core; plane; comparison; projection; module S)

  d = Frame.Reading.equatorial input A B e k
  c = Explicit.Reading.calibration input A B e k
  module X = Core.Reading.At.Image input A B e k d c using (face; image)
  module Y = Plane.Reading.Image input A B e k using (face; image)
  module Parts = Frame.Pointwise X.face H.projection Y.face

  Face : Type₀
  Face = X.face ∙ H.projection ≡ Y.face

  adjusted : fst H.S.source ≡ fst H.S.finish → H.S.Fill (fst H.S.finish)
  adjusted p = subst H.S.Fill p (snd H.S.source)

  based : Face → cong adjusted X.face ∙ snd H.core ≡ cong adjusted Y.face ∙ snd H.plane
  based = Path.Family.based H.S.Fill {s = H.S.source} {t = H.S.finish}
    {d = H.core} {e = H.plane} H.comparison X.face Y.face
