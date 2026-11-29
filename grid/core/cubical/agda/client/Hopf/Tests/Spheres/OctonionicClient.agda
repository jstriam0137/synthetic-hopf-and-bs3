{-# OPTIONS --safe --cubical #-}
module Hopf.Tests.Spheres.OctonionicClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (north; south)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Homotopy.HSpace using (HSpace)
import Hopf.Spheres.Octonionic as Row

space : HSpace (S₊ 7 , Row.T.e)
space = Row.hspace

hopf : S₊ 15 → S₊ 8
hopf = Row.octonionicHopf

total : Σ (S₊ 8) Row.family ≃ S₊ 15
total = Row.totalEquiv

fibres : (b : S₊ 8) → ∥ fiber hopf b ≃ S₊ 7 ∥₁
fibres = Row.fibersMerely

fibreOfProjection : (b : S₊ 8) → fiber hopf b ≃ Row.family b
fibreOfProjection = Row.fiberChart

northFibre : Row.family (equivFun Row.Endpoint.F.baseEquiv north) ≃ S₊ 7
northFibre = Row.northChart

southFibre : Row.family (equivFun Row.Endpoint.F.baseEquiv south) ≃ S₊ 7
southFibre = Row.southChart
