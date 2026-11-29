{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfResearch.FiniteThom where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Susp.Base
open import HopfResearch.SphericalThom
import Hopf.Spheres.Quaternionic as H
import Hopf.Spheres.Octonionic as O

module Quaternions = SphereFamily 2 6 (λ p → znots (cong (_∸ 3) p))
  (H.Endpoint.F.baseEquiv .fst north) H.family H.northChart H.totalEquiv

module Octonions = SphereFamily 6 14 (λ p → znots (cong (_∸ 7) p))
  (O.Endpoint.F.baseEquiv .fst north) O.family O.northChart O.totalEquiv

quaternionic-classes : Classes 4 (Pushout (λ _ → tt) H.quaternionicHopf)
quaternionic-classes = Quaternions.classes

octonionic-classes : Classes 8 (Pushout (λ _ → tt) O.octonionicHopf)
octonionic-classes = Octonions.classes
