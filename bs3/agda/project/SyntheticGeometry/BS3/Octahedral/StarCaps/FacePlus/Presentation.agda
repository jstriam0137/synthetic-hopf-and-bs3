{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.FacePlus.Presentation where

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
  V-v01 V-v11 V-v21 V-e011 V-e111 V-e211 V-f111 : Vertex

data Edge : Type where
  E-a0111 E-a0112 E-a1110 E-a1112 E-a2110 E-a2111 E-b1110 E-c1110 E-b1111 E-c1111 E-b1112 E-c1112 : Edge

data Triangle : Type where
  F-t11101 F-t11102 F-t11110 F-t11112 F-t11120 F-t11121 : Triangle

source : Edge → Vertex
source E-a0111 = V-v11
source E-a0112 = V-v21
source E-a1110 = V-v01
source E-a1112 = V-v21
source E-a2110 = V-v01
source E-a2111 = V-v11
source E-b1110 = V-e011
source E-c1110 = V-v01
source E-b1111 = V-e111
source E-c1111 = V-v11
source E-b1112 = V-e211
source E-c1112 = V-v21

target : Edge → Vertex
target E-a0111 = V-e011
target E-a0112 = V-e011
target E-a1110 = V-e111
target E-a1112 = V-e111
target E-a2110 = V-e211
target E-a2111 = V-e211
target E-b1110 = V-f111
target E-c1110 = V-f111
target E-b1111 = V-f111
target E-c1111 = V-f111
target E-b1112 = V-f111
target E-c1112 = V-f111

first : Triangle → Edge
first F-t11101 = E-a0111
first F-t11102 = E-a0112
first F-t11110 = E-a1110
first F-t11112 = E-a1112
first F-t11120 = E-a2110
first F-t11121 = E-a2111

last : Triangle → Edge
last F-t11101 = E-b1110
last F-t11102 = E-b1110
last F-t11110 = E-b1111
last F-t11112 = E-b1111
last F-t11120 = E-b1112
last F-t11121 = E-b1112

long : Triangle → Edge
long F-t11101 = E-c1111
long F-t11102 = E-c1112
long F-t11110 = E-c1110
long F-t11112 = E-c1112
long F-t11120 = E-c1110
long F-t11121 = E-c1111

presentation : P.Presentation ℓ-zero
P.Presentation.Vertex presentation = Vertex
P.Presentation.Edge presentation = Edge
P.Presentation.Triangle presentation = Triangle
P.Presentation.source presentation = source
P.Presentation.target presentation = target
P.Presentation.first presentation = first
P.Presentation.last presentation = last
P.Presentation.long presentation = long
P.Presentation.endpoint₀₁ presentation F-t11101 = refl
P.Presentation.endpoint₀₁ presentation F-t11102 = refl
P.Presentation.endpoint₀₁ presentation F-t11110 = refl
P.Presentation.endpoint₀₁ presentation F-t11112 = refl
P.Presentation.endpoint₀₁ presentation F-t11120 = refl
P.Presentation.endpoint₀₁ presentation F-t11121 = refl
P.Presentation.endpoint₁₂ presentation F-t11101 = refl
P.Presentation.endpoint₁₂ presentation F-t11102 = refl
P.Presentation.endpoint₁₂ presentation F-t11110 = refl
P.Presentation.endpoint₁₂ presentation F-t11112 = refl
P.Presentation.endpoint₁₂ presentation F-t11120 = refl
P.Presentation.endpoint₁₂ presentation F-t11121 = refl
P.Presentation.endpoint₂₃ presentation F-t11101 = refl
P.Presentation.endpoint₂₃ presentation F-t11102 = refl
P.Presentation.endpoint₂₃ presentation F-t11110 = refl
P.Presentation.endpoint₂₃ presentation F-t11112 = refl
P.Presentation.endpoint₂₃ presentation F-t11120 = refl
P.Presentation.endpoint₂₃ presentation F-t11121 = refl

Cap : Type
Cap = P.Realization presentation

root : Cap
root = Pushout.inl (P.point V-v01)
