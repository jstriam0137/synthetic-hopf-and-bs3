{-# OPTIONS --safe --cubical #-}
module Hopf.Tests.Spheres.ComplexClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (north; south)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Homotopy.HSpace using (HSpace)
import Hopf.Spheres.Complex as Row

space : HSpace (S₊ 1 , Row.T.e)
space = Row.hspace

hopf : S₊ 3 → S₊ 2
hopf = Row.complexHopf

total : Σ (S₊ 2) Row.family ≃ S₊ 3
total = Row.totalEquiv

fibres : (b : S₊ 2) → ∥ fiber hopf b ≃ S₊ 1 ∥₁
fibres = Row.fibersMerely

fibreOfProjection : (b : S₊ 2) → fiber hopf b ≃ Row.family b
fibreOfProjection = Row.fiberChart

northFibre : Row.family (equivFun Row.Endpoint.F.baseEquiv north) ≃ S₊ 1
northFibre = Row.northChart

southFibre : Row.family (equivFun Row.Endpoint.F.baseEquiv south) ≃ S₊ 1
southFibre = Row.southChart
