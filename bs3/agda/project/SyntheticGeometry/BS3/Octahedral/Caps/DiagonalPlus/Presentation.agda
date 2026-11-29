{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Caps.DiagonalPlus.Presentation where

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
  V-v01 V-v11 V-v21 V-e001 V-e010 V-e011 V-e101 V-e110 V-e111 V-e201 V-e210 V-e211 V-f100 V-f010 V-f110 V-f001 V-f101 V-f011 V-f111 : Vertex

data Edge : Type where
  E-a0012 E-a0101 E-a0111 E-a0112 E-a1012 E-a1100 E-a1110 E-a1112 E-a2011 E-a2100 E-a2110 E-a2111 E-c1000 E-b1001 E-b1002 E-b0100 E-c0101 E-b0102 E-b1100 E-c1100 E-b1101 E-c1101 E-b1102 E-b0010 E-b0011 E-c0012 E-b1010 E-c1010 E-b1011 E-b1012 E-c1012 E-b0110 E-b0111 E-c0111 E-b0112 E-c0112 E-b1110 E-c1110 E-b1111 E-c1111 E-b1112 E-c1112 : Edge

data Triangle : Type where
  F-t10010 F-t10020 F-t01001 F-t01021 F-t11001 F-t11010 F-t11020 F-t11021 F-t00102 F-t00112 F-t10102 F-t10110 F-t10112 F-t10120 F-t01101 F-t01102 F-t01112 F-t01121 F-t11101 F-t11102 F-t11110 F-t11112 F-t11120 F-t11121 : Triangle

source : Edge → Vertex
source E-a0012 = V-v21
source E-a0101 = V-v11
source E-a0111 = V-v11
source E-a0112 = V-v21
source E-a1012 = V-v21
source E-a1100 = V-v01
source E-a1110 = V-v01
source E-a1112 = V-v21
source E-a2011 = V-v11
source E-a2100 = V-v01
source E-a2110 = V-v01
source E-a2111 = V-v11
source E-c1000 = V-v01
source E-b1001 = V-e110
source E-b1002 = V-e210
source E-b0100 = V-e010
source E-c0101 = V-v11
source E-b0102 = V-e201
source E-b1100 = V-e010
source E-c1100 = V-v01
source E-b1101 = V-e110
source E-c1101 = V-v11
source E-b1102 = V-e211
source E-b0010 = V-e001
source E-b0011 = V-e101
source E-c0012 = V-v21
source E-b1010 = V-e001
source E-c1010 = V-v01
source E-b1011 = V-e111
source E-b1012 = V-e210
source E-c1012 = V-v21
source E-b0110 = V-e011
source E-b0111 = V-e101
source E-c0111 = V-v11
source E-b0112 = V-e201
source E-c0112 = V-v21
source E-b1110 = V-e011
source E-c1110 = V-v01
source E-b1111 = V-e111
source E-c1111 = V-v11
source E-b1112 = V-e211
source E-c1112 = V-v21

target : Edge → Vertex
target E-a0012 = V-e001
target E-a0101 = V-e010
target E-a0111 = V-e011
target E-a0112 = V-e011
target E-a1012 = V-e101
target E-a1100 = V-e110
target E-a1110 = V-e111
target E-a1112 = V-e111
target E-a2011 = V-e201
target E-a2100 = V-e210
target E-a2110 = V-e211
target E-a2111 = V-e211
target E-c1000 = V-f100
target E-b1001 = V-f100
target E-b1002 = V-f100
target E-b0100 = V-f010
target E-c0101 = V-f010
target E-b0102 = V-f010
target E-b1100 = V-f110
target E-c1100 = V-f110
target E-b1101 = V-f110
target E-c1101 = V-f110
target E-b1102 = V-f110
target E-b0010 = V-f001
target E-b0011 = V-f001
target E-c0012 = V-f001
target E-b1010 = V-f101
target E-c1010 = V-f101
target E-b1011 = V-f101
target E-b1012 = V-f101
target E-c1012 = V-f101
target E-b0110 = V-f011
target E-b0111 = V-f011
target E-c0111 = V-f011
target E-b0112 = V-f011
target E-c0112 = V-f011
target E-b1110 = V-f111
target E-c1110 = V-f111
target E-b1111 = V-f111
target E-c1111 = V-f111
target E-b1112 = V-f111
target E-c1112 = V-f111

first : Triangle → Edge
first F-t10010 = E-a1100
first F-t10020 = E-a2100
first F-t01001 = E-a0101
first F-t01021 = E-a2011
first F-t11001 = E-a0101
first F-t11010 = E-a1100
first F-t11020 = E-a2110
first F-t11021 = E-a2111
first F-t00102 = E-a0012
first F-t00112 = E-a1012
first F-t10102 = E-a0012
first F-t10110 = E-a1110
first F-t10112 = E-a1112
first F-t10120 = E-a2100
first F-t01101 = E-a0111
first F-t01102 = E-a0112
first F-t01112 = E-a1012
first F-t01121 = E-a2011
first F-t11101 = E-a0111
first F-t11102 = E-a0112
first F-t11110 = E-a1110
first F-t11112 = E-a1112
first F-t11120 = E-a2110
first F-t11121 = E-a2111

last : Triangle → Edge
last F-t10010 = E-b1001
last F-t10020 = E-b1002
last F-t01001 = E-b0100
last F-t01021 = E-b0102
last F-t11001 = E-b1100
last F-t11010 = E-b1101
last F-t11020 = E-b1102
last F-t11021 = E-b1102
last F-t00102 = E-b0010
last F-t00112 = E-b0011
last F-t10102 = E-b1010
last F-t10110 = E-b1011
last F-t10112 = E-b1011
last F-t10120 = E-b1012
last F-t01101 = E-b0110
last F-t01102 = E-b0110
last F-t01112 = E-b0111
last F-t01121 = E-b0112
last F-t11101 = E-b1110
last F-t11102 = E-b1110
last F-t11110 = E-b1111
last F-t11112 = E-b1111
last F-t11120 = E-b1112
last F-t11121 = E-b1112

long : Triangle → Edge
long F-t10010 = E-c1000
long F-t10020 = E-c1000
long F-t01001 = E-c0101
long F-t01021 = E-c0101
long F-t11001 = E-c1101
long F-t11010 = E-c1100
long F-t11020 = E-c1100
long F-t11021 = E-c1101
long F-t00102 = E-c0012
long F-t00112 = E-c0012
long F-t10102 = E-c1012
long F-t10110 = E-c1010
long F-t10112 = E-c1012
long F-t10120 = E-c1010
long F-t01101 = E-c0111
long F-t01102 = E-c0112
long F-t01112 = E-c0112
long F-t01121 = E-c0111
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
P.Presentation.endpoint₀₁ presentation F-t10010 = refl
P.Presentation.endpoint₀₁ presentation F-t10020 = refl
P.Presentation.endpoint₀₁ presentation F-t01001 = refl
P.Presentation.endpoint₀₁ presentation F-t01021 = refl
P.Presentation.endpoint₀₁ presentation F-t11001 = refl
P.Presentation.endpoint₀₁ presentation F-t11010 = refl
P.Presentation.endpoint₀₁ presentation F-t11020 = refl
P.Presentation.endpoint₀₁ presentation F-t11021 = refl
P.Presentation.endpoint₀₁ presentation F-t00102 = refl
P.Presentation.endpoint₀₁ presentation F-t00112 = refl
P.Presentation.endpoint₀₁ presentation F-t10102 = refl
P.Presentation.endpoint₀₁ presentation F-t10110 = refl
P.Presentation.endpoint₀₁ presentation F-t10112 = refl
P.Presentation.endpoint₀₁ presentation F-t10120 = refl
P.Presentation.endpoint₀₁ presentation F-t01101 = refl
P.Presentation.endpoint₀₁ presentation F-t01102 = refl
P.Presentation.endpoint₀₁ presentation F-t01112 = refl
P.Presentation.endpoint₀₁ presentation F-t01121 = refl
P.Presentation.endpoint₀₁ presentation F-t11101 = refl
P.Presentation.endpoint₀₁ presentation F-t11102 = refl
P.Presentation.endpoint₀₁ presentation F-t11110 = refl
P.Presentation.endpoint₀₁ presentation F-t11112 = refl
P.Presentation.endpoint₀₁ presentation F-t11120 = refl
P.Presentation.endpoint₀₁ presentation F-t11121 = refl
P.Presentation.endpoint₁₂ presentation F-t10010 = refl
P.Presentation.endpoint₁₂ presentation F-t10020 = refl
P.Presentation.endpoint₁₂ presentation F-t01001 = refl
P.Presentation.endpoint₁₂ presentation F-t01021 = refl
P.Presentation.endpoint₁₂ presentation F-t11001 = refl
P.Presentation.endpoint₁₂ presentation F-t11010 = refl
P.Presentation.endpoint₁₂ presentation F-t11020 = refl
P.Presentation.endpoint₁₂ presentation F-t11021 = refl
P.Presentation.endpoint₁₂ presentation F-t00102 = refl
P.Presentation.endpoint₁₂ presentation F-t00112 = refl
P.Presentation.endpoint₁₂ presentation F-t10102 = refl
P.Presentation.endpoint₁₂ presentation F-t10110 = refl
P.Presentation.endpoint₁₂ presentation F-t10112 = refl
P.Presentation.endpoint₁₂ presentation F-t10120 = refl
P.Presentation.endpoint₁₂ presentation F-t01101 = refl
P.Presentation.endpoint₁₂ presentation F-t01102 = refl
P.Presentation.endpoint₁₂ presentation F-t01112 = refl
P.Presentation.endpoint₁₂ presentation F-t01121 = refl
P.Presentation.endpoint₁₂ presentation F-t11101 = refl
P.Presentation.endpoint₁₂ presentation F-t11102 = refl
P.Presentation.endpoint₁₂ presentation F-t11110 = refl
P.Presentation.endpoint₁₂ presentation F-t11112 = refl
P.Presentation.endpoint₁₂ presentation F-t11120 = refl
P.Presentation.endpoint₁₂ presentation F-t11121 = refl
P.Presentation.endpoint₂₃ presentation F-t10010 = refl
P.Presentation.endpoint₂₃ presentation F-t10020 = refl
P.Presentation.endpoint₂₃ presentation F-t01001 = refl
P.Presentation.endpoint₂₃ presentation F-t01021 = refl
P.Presentation.endpoint₂₃ presentation F-t11001 = refl
P.Presentation.endpoint₂₃ presentation F-t11010 = refl
P.Presentation.endpoint₂₃ presentation F-t11020 = refl
P.Presentation.endpoint₂₃ presentation F-t11021 = refl
P.Presentation.endpoint₂₃ presentation F-t00102 = refl
P.Presentation.endpoint₂₃ presentation F-t00112 = refl
P.Presentation.endpoint₂₃ presentation F-t10102 = refl
P.Presentation.endpoint₂₃ presentation F-t10110 = refl
P.Presentation.endpoint₂₃ presentation F-t10112 = refl
P.Presentation.endpoint₂₃ presentation F-t10120 = refl
P.Presentation.endpoint₂₃ presentation F-t01101 = refl
P.Presentation.endpoint₂₃ presentation F-t01102 = refl
P.Presentation.endpoint₂₃ presentation F-t01112 = refl
P.Presentation.endpoint₂₃ presentation F-t01121 = refl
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
