{-# OPTIONS --safe --cubical #-}
module Hopf.Tests.Spheres.QuaternionicClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (north; south)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Homotopy.HSpace using (HSpace)
import Hopf.Spheres.Quaternionic as Row

space : HSpace (S₊ 3 , Row.T.e)
space = Row.hspace

hopf : S₊ 7 → S₊ 4
hopf = Row.quaternionicHopf

total : Σ (S₊ 4) Row.family ≃ S₊ 7
total = Row.totalEquiv

fibres : (b : S₊ 4) → ∥ fiber hopf b ≃ S₊ 3 ∥₁
fibres = Row.fibersMerely

fibreOfProjection : (b : S₊ 4) → fiber hopf b ≃ Row.family b
fibreOfProjection = Row.fiberChart

northFibre : Row.family (equivFun Row.Endpoint.F.baseEquiv north) ≃ S₊ 3
northFibre = Row.northChart

southFibre : Row.family (equivFun Row.Endpoint.F.baseEquiv south) ≃ S₊ 3
southFibre = Row.southChart
