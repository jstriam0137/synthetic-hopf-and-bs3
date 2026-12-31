{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChosenProbe where

-- Fixed comparison fibre, independent of all Adams-stage choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I; module From)
open import ProbeCupChoice using (chosen; agrees)
import ProbeIntegralEquation
open ST using (∣_∣₂)

private module L = ProbeIntegralEquation.Given chosen using (integral; reads-integral)

c : G →∙ I.Z
c = L.integral

abstract
  reads : ∣ I.s ∘∙ c ∣₂ ≡ C.h
  reads = T.rec (ST.squash₂ _ _) L.reads-integral (Iso.fun ST.PathIdTrunc₀Iso agrees)

open From c public using (U; p₀; to-G; f; equations)
