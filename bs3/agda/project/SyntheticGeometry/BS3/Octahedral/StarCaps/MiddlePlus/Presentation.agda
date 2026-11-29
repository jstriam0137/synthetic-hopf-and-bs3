{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.MiddlePlus.Presentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells

data Vertex : Type where
  V-v11 V-v21 V-e011 V-f011 V-f111 : Vertex

data Edge : Type where
  E-a0111 E-a0112 E-b0110 E-c0111 E-c0112 E-b1110 E-c1111 E-c1112 : Edge

data Triangle : Type where
  F-t01101 F-t01102 F-t11101 F-t11102 : Triangle

source : Edge → Vertex
source E-a0111 = V-v11
source E-a0112 = V-v21
source E-b0110 = V-e011
source E-c0111 = V-v11
source E-c0112 = V-v21
source E-b1110 = V-e011
source E-c1111 = V-v11
source E-c1112 = V-v21

target : Edge → Vertex
target E-a0111 = V-e011
target E-a0112 = V-e011
target E-b0110 = V-f011
target E-c0111 = V-f011
target E-c0112 = V-f011
target E-b1110 = V-f111
target E-c1111 = V-f111
target E-c1112 = V-f111

first : Triangle → Edge
first F-t01101 = E-a0111
first F-t01102 = E-a0112
first F-t11101 = E-a0111
first F-t11102 = E-a0112

last : Triangle → Edge
last F-t01101 = E-b0110
last F-t01102 = E-b0110
last F-t11101 = E-b1110
last F-t11102 = E-b1110

long : Triangle → Edge
long F-t01101 = E-c0111
long F-t01102 = E-c0112
long F-t11101 = E-c1111
long F-t11102 = E-c1112

presentation : P.Presentation ℓ-zero
P.Presentation.Vertex presentation = Vertex
P.Presentation.Edge presentation = Edge
P.Presentation.Triangle presentation = Triangle
P.Presentation.source presentation = source
P.Presentation.target presentation = target
P.Presentation.first presentation = first
P.Presentation.last presentation = last
P.Presentation.long presentation = long
P.Presentation.endpoint₀₁ presentation F-t01101 = refl
P.Presentation.endpoint₀₁ presentation F-t01102 = refl
P.Presentation.endpoint₀₁ presentation F-t11101 = refl
P.Presentation.endpoint₀₁ presentation F-t11102 = refl
P.Presentation.endpoint₁₂ presentation F-t01101 = refl
P.Presentation.endpoint₁₂ presentation F-t01102 = refl
P.Presentation.endpoint₁₂ presentation F-t11101 = refl
P.Presentation.endpoint₁₂ presentation F-t11102 = refl
P.Presentation.endpoint₂₃ presentation F-t01101 = refl
P.Presentation.endpoint₂₃ presentation F-t01102 = refl
P.Presentation.endpoint₂₃ presentation F-t11101 = refl
P.Presentation.endpoint₂₃ presentation F-t11102 = refl

Cap : Type
Cap = P.Realization presentation

root : Cap
root = Pushout.inl (P.point V-v11)
