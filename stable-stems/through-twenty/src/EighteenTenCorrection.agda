{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenCorrection where

-- The involutions on S⁹ map to a line, detected by the ξ-coordinate
-- of the stable η product. Use this canonical projection to remove
-- all ambiguity coming from suspended involutions.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C)
open import EighteenNineBound using (E₉; B; X; c)
open import EighteenNineAttachment using (suspends)
open import EighteenOctonionicCharts using (z; v; fourth; module Nine)
open import EighteenTenEta using (read; marked; two-eta)
open import NineteenExponent using (module P)
import EighteenSevenEta as S
import NineteenMarked as M
import InvolutionCorrection

abstract
  detector : InvolutionCorrection.Detector B (fst E₉ v)
  detector = InvolutionCorrection.Coordinate.detector P.binary M.chart M.ξ M.first read two-eta (fst E₉ v) marked

open InvolutionCorrection.Image {X} {B} c Nine.chart
  z v (send {n = 2} S.double S.y S.two) Nine.first Nine.second fourth
  E₉ suspends detector public using (r; V; action; shift; normalize; clean; independent)
