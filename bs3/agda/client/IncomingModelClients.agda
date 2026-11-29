{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module IncomingModelClients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.IncomingTargetNorthModel as N
import SyntheticGeometry.BS3.Selected.IncomingTargetSouthModel as S

module Models (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  private module North = N.Reading input B e k
  private module South = S.Reading input B e k

  north-core : North.S.normalized ≡ North.D.core
  north-core = North.core
  north-plane : North.PB.bridge ≡ North.D.plane
  north-plane = North.plane

  south-core : South.S.normalized ≡ South.D.core
  south-core = South.core
  south-plane : South.PB.bridge ≡ South.D.plane
  south-plane = South.plane
