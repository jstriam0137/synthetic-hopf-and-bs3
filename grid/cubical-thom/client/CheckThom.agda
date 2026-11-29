{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module CheckThom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
import Hopf.Spheres.Quaternionic as H
import Hopf.Spheres.Octonionic as O
open import HopfResearch.SphericalThom using (Classes)
import HopfResearch.FiniteThom as F

quaternionic : Classes 4 (Pushout (λ _ → tt) H.quaternionicHopf)
quaternionic = F.quaternionic-classes

octonionic : Classes 8 (Pushout (λ _ → tt) O.octonionicHopf)
octonionic = F.octonionic-classes

module H⁴ = Classes quaternionic
module O⁸ = Classes octonionic

quaternionic-coefficient :
  invEq (fst H⁴.upper) (H⁴.lower .fst .fst (pos 1) ⌣ H⁴.lower .fst .fst (pos 1)) ≡ pos 1
quaternionic-coefficient = H⁴.coefficient

octonionic-coefficient :
  invEq (fst O⁸.upper) (O⁸.lower .fst .fst (pos 1) ⌣ O⁸.lower .fst .fst (pos 1)) ≡ pos 1
octonionic-coefficient = O⁸.coefficient
