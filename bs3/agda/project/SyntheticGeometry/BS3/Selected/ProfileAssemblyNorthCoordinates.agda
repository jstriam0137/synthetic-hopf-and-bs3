{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyNorthCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneLaw as Law
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthExplicitImageRoute as Explicit
import SyntheticGeometry.BS3.Selected.DependentReadingDataPath as Path
import SyntheticGeometry.BS3.Selected.ProfileAssemblyImage as Image
import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad as Q
import Cubical.HITs.Susp as Susp

module At (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module H = Target.Reading input A B e k using (core; plane; comparison; projection; module S)

  d = Frame.Reading.equatorial input A B e k
  c = Explicit.Reading.calibration input A B e k
  module X = Core.Reading.At.Image input A B e k d c using (face; image)
  module Y = Plane.Reading.Image input A B e k using (face; image)
  module V = Q.At {A = Susp.Susp (Susp.Susp A)} {n = Susp.north} {s = Susp.south}
  a = cong (cong V.pack) X.face
  target = cong (cong V.pack) H.projection
  b = cong (cong V.pack) Y.face
  module Parts = Q.Paste a target b using (Component; assemble; AtEdge; assemble-edges)

  Face : Type₀
  Face = a ∙ target ≡ b

  adjusted : (p : fst (V.total H.S.source) ≡ fst (V.total H.S.finish)) → V.Fill (fst (V.total H.S.finish))
  adjusted p = subst V.Fill p (snd H.S.source)

  based : Face → cong adjusted a ∙ snd H.core ≡ cong adjusted b ∙ snd H.plane
  based h = Path.Family.based V.Fill
    {s = V.total H.S.source} {t = V.total H.S.finish}
    {d = V.project {a = H.S.source} {b = H.S.finish} H.core}
    {e = V.project {a = H.S.source} {b = H.S.finish} H.plane}
    (cong (V.project {a = H.S.source} {b = H.S.finish}) H.comparison) a b h
