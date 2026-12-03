{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorCobarWordFaces where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.List as L
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as Poly
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as Normal
import HopfInvariantOne.Algebra.MilnorCocycle as Face
import HopfInvariantOne.Algebra.MilnorCoassociativity as Natural
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as V
import HopfInvariantOne.Algebra.MilnorWordPolynomialScalars as Constants
import HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial as Schedule
import HopfInvariantOne.Algebra.MilnorBlockBarEvaluation as Bar
import HopfInvariantOne.Algebra.MilnorProjection as Projection

module At (p : ℕ) where
  Slot = V.Grade p
  R = V.R p
  module A = CommRingStr (R .snd)
  module W = Schedule.At.W R (V.two-zero p) Slot V.monomial using (wordValue; word-zero; append-value)
  module Core = Bar.At R (V.two-zero p) (Constants.At.constant p) Slot
    (λ v → Projection.InRing.generatorProjection R (V.monomial v)) (λ _ → refl)
  open Core public using (Blocks; module Test; merge; pull; module Coface; module InsertUnit; module Product)

  module Read (w : V.Grade p) = Core.Read Scalars (V.At.coeff p w)
