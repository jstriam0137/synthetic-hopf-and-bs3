{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAxisIdentitySection9 where

-- The actual identity section used by the common finite-table factory.
-- It is obtained from the literal stage17 axis chart, then retains all
-- nine layers needed for carrier evaluation. Its probe universality is
-- proved separately by the mixed wall comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide)
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Geometry.GridUnitPrincipalCarriers as Principal
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.Stage17DropPostLaws9 as Drop
import Hopf.Geometry.GridUnitAxisChart17 as Charts

module Construction (a : AlgebraCase) (side : UnitSide) where
  module D = Data.Construction a using
    (AmbientInput; AmbientProper; AmbientFace; ambient-weaken; ambient-rank)
  module P = Principal.Construction a using (AxisBoundary)
  module C = Core.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank using (Cochain9)
  module L = Drop.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank using (drop9)
  module G = Charts.Construction a side using (module Target)

  identitySection : C.Cochain9 (P.AxisBoundary side) (Sphere a)
  identitySection = L.drop9
    (equivFun (G.Target.sphereChart (Sphere a)) (idfun (Sphere a)))
