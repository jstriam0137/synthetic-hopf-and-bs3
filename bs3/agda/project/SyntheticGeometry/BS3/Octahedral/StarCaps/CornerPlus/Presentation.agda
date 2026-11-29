{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.CornerPlus.Presentation where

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
  V-v01 V-e110 V-e111 V-e210 V-e211 V-f100 V-f110 V-f101 V-f111 : Vertex

data Edge : Type where
  E-a1100 E-a1110 E-a2100 E-a2110 E-c1000 E-b1001 E-b1002 E-c1100 E-b1101 E-b1102 E-c1010 E-b1011 E-b1012 E-c1110 E-b1111 E-b1112 : Edge

data Triangle : Type where
  F-t10010 F-t10020 F-t11010 F-t11020 F-t10110 F-t10120 F-t11110 F-t11120 : Triangle

source : Edge → Vertex
source E-a1100 = V-v01
source E-a1110 = V-v01
source E-a2100 = V-v01
source E-a2110 = V-v01
source E-c1000 = V-v01
source E-b1001 = V-e110
source E-b1002 = V-e210
source E-c1100 = V-v01
source E-b1101 = V-e110
source E-b1102 = V-e211
source E-c1010 = V-v01
source E-b1011 = V-e111
source E-b1012 = V-e210
source E-c1110 = V-v01
source E-b1111 = V-e111
source E-b1112 = V-e211

target : Edge → Vertex
target E-a1100 = V-e110
target E-a1110 = V-e111
target E-a2100 = V-e210
target E-a2110 = V-e211
target E-c1000 = V-f100
target E-b1001 = V-f100
target E-b1002 = V-f100
target E-c1100 = V-f110
target E-b1101 = V-f110
target E-b1102 = V-f110
target E-c1010 = V-f101
target E-b1011 = V-f101
target E-b1012 = V-f101
target E-c1110 = V-f111
target E-b1111 = V-f111
target E-b1112 = V-f111

first : Triangle → Edge
first F-t10010 = E-a1100
first F-t10020 = E-a2100
first F-t11010 = E-a1100
first F-t11020 = E-a2110
first F-t10110 = E-a1110
first F-t10120 = E-a2100
first F-t11110 = E-a1110
first F-t11120 = E-a2110

last : Triangle → Edge
last F-t10010 = E-b1001
last F-t10020 = E-b1002
last F-t11010 = E-b1101
last F-t11020 = E-b1102
last F-t10110 = E-b1011
last F-t10120 = E-b1012
last F-t11110 = E-b1111
last F-t11120 = E-b1112

long : Triangle → Edge
long F-t10010 = E-c1000
long F-t10020 = E-c1000
long F-t11010 = E-c1100
long F-t11020 = E-c1100
long F-t10110 = E-c1010
long F-t10120 = E-c1010
long F-t11110 = E-c1110
long F-t11120 = E-c1110

presentation : P.Presentation ℓ-zero
P.Presentation.Vertex presentation = Vertex
P.Presentation.Edge presentation = Edge
P.Presentation.Triangle presentation = Triangle
P.Presentation.source presentation = source
P.Presentation.target presentation = target
P.Presentation.first presentation = first
P.Presentation.last presentation = last
P.Presentation.long presentation = long
P.Presentation.endpoint₀₁ presentation F-t10010 = refl
P.Presentation.endpoint₀₁ presentation F-t10020 = refl
P.Presentation.endpoint₀₁ presentation F-t11010 = refl
P.Presentation.endpoint₀₁ presentation F-t11020 = refl
P.Presentation.endpoint₀₁ presentation F-t10110 = refl
P.Presentation.endpoint₀₁ presentation F-t10120 = refl
P.Presentation.endpoint₀₁ presentation F-t11110 = refl
P.Presentation.endpoint₀₁ presentation F-t11120 = refl
P.Presentation.endpoint₁₂ presentation F-t10010 = refl
P.Presentation.endpoint₁₂ presentation F-t10020 = refl
P.Presentation.endpoint₁₂ presentation F-t11010 = refl
P.Presentation.endpoint₁₂ presentation F-t11020 = refl
P.Presentation.endpoint₁₂ presentation F-t10110 = refl
P.Presentation.endpoint₁₂ presentation F-t10120 = refl
P.Presentation.endpoint₁₂ presentation F-t11110 = refl
P.Presentation.endpoint₁₂ presentation F-t11120 = refl
P.Presentation.endpoint₂₃ presentation F-t10010 = refl
P.Presentation.endpoint₂₃ presentation F-t10020 = refl
P.Presentation.endpoint₂₃ presentation F-t11010 = refl
P.Presentation.endpoint₂₃ presentation F-t11020 = refl
P.Presentation.endpoint₂₃ presentation F-t10110 = refl
P.Presentation.endpoint₂₃ presentation F-t10120 = refl
P.Presentation.endpoint₂₃ presentation F-t11110 = refl
P.Presentation.endpoint₂₃ presentation F-t11120 = refl

Cap : Type
Cap = P.Realization presentation

root : Cap
root = Pushout.inl (P.point V-v01)
