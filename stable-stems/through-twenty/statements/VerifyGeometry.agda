{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module VerifyGeometry where

-- Use the multiplication derived from BS³ both for S⁷ and as input to
-- the exclusion of other dimensions.

open import Summary
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (S1-HSpace)
open import Hopf.Homotopy.RealSign using (real-HSpace)
import Hopf.Homotopy.HSpaceNormalization as Normalize
import OctonionicMultiplication as Products
import OctonionicExclusion as HIO
import HopfInvariantOne.Continuation.SphericalDimensionReadback as Dimension
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Construction
import BS3OctonionicProjection as Oct

private
  module D = Construction.Construction Polar.agreement
    using (multiply; unit-left; unit-right; BS3∙; connected; loops-sphere)
  module Q = Normalize.Coherence (S₊∙ 3) D.multiply D.unit-left D.unit-right

geometry : Geometry
Geometry.real geometry = real-HSpace
Geometry.complex geometry = S1-HSpace
Geometry.quaternionic geometry = Q.hspace
Geometry.octonionic geometry = Products.octonionic-hspace
Geometry.only-four geometry n h = Dimension.read n (HIO.classification Products.octonionic-hspace n h)
Geometry.BS³ geometry = D.BS3∙
Geometry.connected geometry = D.connected
Geometry.loops geometry = D.loops-sphere
Geometry.projection geometry = Oct.projection
Geometry.fibre geometry = Oct.pointed-fibre
