{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Complex where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊)
open import Hopf.Spheres.Index using (complex; complex⁺; Sphere)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Homotopy.UniformGridTranslationsFromEvaluation as Trans
import Hopf.Spheres.UnitSections2 as Unit
import Hopf.Spheres.PositiveHopf as Hopf

module T = Trans.Construction complex (Input.At.concrete complex)
module Read = Unit.Complex (Sphere complex)
module Axes = T.WithReadbacks (Read.leftSection T.M.identitySection) (Read.rightSection T.M.identitySection)
module Endpoint = Hopf.Construction complex⁺ T.e T.M.multiply Axes.leftTranslation Axes.rightTranslation
open Endpoint public using (hspace; multiply; family; totalEquiv; fiberChart; fibersMerely; northChart; southChart)

complexHopf : S₊ 3 → S₊ 2
complexHopf = Endpoint.projection
