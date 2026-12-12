{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3OctonionicProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Pointed using (_→∙_; _≃∙_; typ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Group.LES using (module π'LES)
import Cubical.HITs.PropositionalTruncation as T
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements

private module D = Supplements.Construction Polar.agreement

-- This is the Octonion module exported by SyntheticGeometry.BS3.Closed.
-- Its mixed square uses the associator of the quaternionic projective plane.
projection : S₊∙ 15 →∙ S₊∙ 8
projection = D.Octonion.projection

pointed-fibre : π'LES.fib projection ≃∙ S₊∙ 7
pointed-fibre = D.Octonion.base-fiber

spherical : T.∥ typ (π'LES.fib projection) ≃ S₊ 7 ∥₁
spherical = T.∣ fst pointed-fibre ∣₁

open D.Octonion.Plane public using (Plane; line; quotient-by-line)
