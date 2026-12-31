{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicMultiplication where

-- The multiplication already used to construct the Hopf fibration
-- from BS³. The degree-16 obstruction needs only an H-space, so no
-- comparison with the grid multiplication is required.
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Hopf.Homotopy.HSpaceNormalization as Normalize
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Construction

private
  module D = Construction.Construction Polar.agreement using (module Octonion)
  open D.Octonion using (octonion-product; octonion-left-unit; octonion-right-unit)
  module M = Normalize.Coherence (S₊∙ 7)
    octonion-product octonion-left-unit octonion-right-unit using (hspace)

octonionic-hspace : HSpace (S₊∙ 7)
octonionic-hspace = M.hspace
