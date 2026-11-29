{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.FlagSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma
import Cubical.Data.Sum as Sum
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.NumericPresentation as N
open import SyntheticGeometry.BS3.Octahedral.NumericConeSphere
open import SyntheticGeometry.BS3.Octahedral.NumericFlags
open import SyntheticGeometry.BS3.Octahedral.NumericSphere

standard-point : F.Standard.ConeRealization
standard-point = P.realization-vertex (Sum.inl (S.x₀ , false))

numeric-signed-point :
  fst N.numeric-cone-signed (Pushout.inl (P.point N.V-v00)) ≡ standard-point
numeric-signed-point =
  cong (fst F.coordinate-realization-equiv)
    (P.relabel-vertex-beta N.numeric-relabelling N.set-vertices N.V-v00)
  ∙ P.relabel-vertex-beta F.coordinate-relabelling F.set-vertex-labels (F.corner S.x₀ false)

flag-sphere : F.Standard.ConeRealization ≃ S₊ 2
flag-sphere = compEquiv (invEquiv N.numeric-cone-signed) numeric-cone-sphere

flag-sphere-point : fst flag-sphere standard-point ≡ S₊∙ 2 .snd
flag-sphere-point = cong (fst numeric-cone-sphere)
  (cong (invEq N.numeric-cone-signed) (sym numeric-signed-point)
    ∙ retEq N.numeric-cone-signed (Pushout.inl (P.point N.V-v00)))

flag-sphere-pointed : (F.Standard.ConeRealization , standard-point) ≃∙ S₊∙ 2
flag-sphere-pointed = flag-sphere , flag-sphere-point

-- Both complete realizations are recognized independently by the exact
-- retained disk certificate. This comparison is pointed; no additional
-- claim of preserving every chosen chamber coordinate is made.
numeric-square-cone : NumericFlags ≃ N.NumericCone
numeric-square-cone = compEquiv numeric-flags-sphere (invEquiv numeric-cone-sphere)

numeric-square-cone-pointed :
  (NumericFlags , v00) ≃∙ (N.NumericCone , Pushout.inl (P.point N.V-v00))
numeric-square-cone-pointed = numeric-square-cone , retEq numeric-cone-sphere (Pushout.inl (P.point N.V-v00))
