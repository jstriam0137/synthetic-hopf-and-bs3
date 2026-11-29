{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.SyntheticS3Delooping where

-- Closed native synthetic construction.  The actual marked polar
-- agreement is proved from the octahedral flag geometry, then supplied
-- to the same descended bundle whose total is contracted by the finite
-- dimension and arbitrary-coefficient cohomology arguments.
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.DeloopingFromAgreement as Delooping

module Construction = Delooping.Construction Polar.agreement using
  (BS3; point; BS3∙; connected; loops-sphere; sphere-to-loops; loops-transport;
   Family; total; geometric-total; total-equivalence;
   total-contractible; geometric-contractible; family-connected;
   fiber-point; fiber-sphere; legacy-loops-sphere; legacy-fiber-sphere;
   legacy-loops-transport; coordinate-change; legacy-inverse-comparison; legacy-pointed-comparison)
open Construction public using
  (BS3; point; BS3∙; connected; loops-sphere; sphere-to-loops; loops-transport;
   Family; total; geometric-total; total-equivalence;
   total-contractible; geometric-contractible; family-connected;
   fiber-point; fiber-sphere; legacy-loops-sphere; legacy-fiber-sphere;
   legacy-loops-transport; coordinate-change; legacy-inverse-comparison; legacy-pointed-comparison)
