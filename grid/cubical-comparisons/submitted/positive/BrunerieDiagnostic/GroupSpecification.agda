{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}

module BrunerieDiagnostic.GroupSpecification where

-- This client connects the independently recomputed number to the
-- upstream group presentation.  The presentation theorem is reused,
-- not reproved by this small client.  It does not claim that the current
-- finite-carrier Hopf projection has been compared with the upstream one.

open import Cubical.Foundations.Prelude using (subst; cong; sym)
open import Cubical.Data.Int.Base using (ℤ; abs)
open import Cubical.Data.Sigma.Base using (fst)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import Cubical.Homotopy.Group.Pi4S3.DirectProof as Direct
open import BrunerieDiagnostic.Normalize

-- Keep the large upstream proof opaque after checking its exact declared
-- presentation type.  The number in that type is still the actual output
-- of Direct.computer on its computational representative.
abstract
  upstream-computational-presentation :
    GroupEquiv (π'Gr 3 (S₊∙ 3))
               (ℤGroup/ (abs (fst Direct.computer Direct.η₃')))
  upstream-computational-presentation = Direct.BrunerieGroupEquiv'

-- π'Gr has shifted indexing: π'Gr 3 (S₊∙ 3) is π_4(S^3).
reproduced-presentation :
  GroupEquiv (π'Gr 3 (S₊∙ 3)) (ℤGroup/ (abs computedBrunerie))
reproduced-presentation =
  subst {A = ℤ}
        {x = fst Direct.computer Direct.η₃'}
        {y = computedBrunerie}
        (λ n → GroupEquiv (π'Gr 3 (S₊∙ 3)) (ℤGroup/ (abs n)))
        (sym computation-agreement)
        upstream-computational-presentation

reproduced-pi4S3 : GroupEquiv (π'Gr 3 (S₊∙ 3)) (ℤGroup/ 2)
reproduced-pi4S3 =
  subst {x = ℤGroup/ (abs computedBrunerie)} {y = ℤGroup/ 2}
        (GroupEquiv (π'Gr 3 (S₊∙ 3)))
        (cong ℤGroup/_ normalization-absolute)
        reproduced-presentation
