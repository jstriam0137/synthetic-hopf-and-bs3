{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Caps.DiagonalMinus.Presentation where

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
  V-v00 V-v10 V-v20 V-e000 V-e001 V-e010 V-e100 V-e101 V-e110 V-e200 V-e201 V-e210 V-f000 V-f100 V-f010 V-f110 V-f001 V-f101 V-f011 : Vertex

data Edge : Type where
  E-a0001 E-a0002 E-a0011 E-a0102 E-a1000 E-a1002 E-a1010 E-a1102 E-a2000 E-a2001 E-a2010 E-a2101 E-b0000 E-c0000 E-b0001 E-c0001 E-b0002 E-c0002 E-b1000 E-b1001 E-c1001 E-b1002 E-c1002 E-b0100 E-c0100 E-b0101 E-b0102 E-c0102 E-b1100 E-b1101 E-c1102 E-b0010 E-c0010 E-b0011 E-c0011 E-b0012 E-b1010 E-c1011 E-b1012 E-c0110 E-b0111 E-b0112 : Edge

data Triangle : Type where
  F-t00001 F-t00002 F-t00010 F-t00012 F-t00020 F-t00021 F-t10001 F-t10002 F-t10012 F-t10021 F-t01002 F-t01010 F-t01012 F-t01020 F-t11002 F-t11012 F-t00101 F-t00110 F-t00120 F-t00121 F-t10101 F-t10121 F-t01110 F-t01120 : Triangle

source : Edge → Vertex
source E-a0001 = V-v10
source E-a0002 = V-v20
source E-a0011 = V-v10
source E-a0102 = V-v20
source E-a1000 = V-v00
source E-a1002 = V-v20
source E-a1010 = V-v00
source E-a1102 = V-v20
source E-a2000 = V-v00
source E-a2001 = V-v10
source E-a2010 = V-v00
source E-a2101 = V-v10
source E-b0000 = V-e000
source E-c0000 = V-v00
source E-b0001 = V-e100
source E-c0001 = V-v10
source E-b0002 = V-e200
source E-c0002 = V-v20
source E-b1000 = V-e000
source E-b1001 = V-e110
source E-c1001 = V-v10
source E-b1002 = V-e210
source E-c1002 = V-v20
source E-b0100 = V-e010
source E-c0100 = V-v00
source E-b0101 = V-e100
source E-b0102 = V-e201
source E-c0102 = V-v20
source E-b1100 = V-e010
source E-b1101 = V-e110
source E-c1102 = V-v20
source E-b0010 = V-e001
source E-c0010 = V-v00
source E-b0011 = V-e101
source E-c0011 = V-v10
source E-b0012 = V-e200
source E-b1010 = V-e001
source E-c1011 = V-v10
source E-b1012 = V-e210
source E-c0110 = V-v00
source E-b0111 = V-e101
source E-b0112 = V-e201

target : Edge → Vertex
target E-a0001 = V-e000
target E-a0002 = V-e000
target E-a0011 = V-e001
target E-a0102 = V-e010
target E-a1000 = V-e100
target E-a1002 = V-e100
target E-a1010 = V-e101
target E-a1102 = V-e110
target E-a2000 = V-e200
target E-a2001 = V-e200
target E-a2010 = V-e201
target E-a2101 = V-e210
target E-b0000 = V-f000
target E-c0000 = V-f000
target E-b0001 = V-f000
target E-c0001 = V-f000
target E-b0002 = V-f000
target E-c0002 = V-f000
target E-b1000 = V-f100
target E-b1001 = V-f100
target E-c1001 = V-f100
target E-b1002 = V-f100
target E-c1002 = V-f100
target E-b0100 = V-f010
target E-c0100 = V-f010
target E-b0101 = V-f010
target E-b0102 = V-f010
target E-c0102 = V-f010
target E-b1100 = V-f110
target E-b1101 = V-f110
target E-c1102 = V-f110
target E-b0010 = V-f001
target E-c0010 = V-f001
target E-b0011 = V-f001
target E-c0011 = V-f001
target E-b0012 = V-f001
target E-b1010 = V-f101
target E-c1011 = V-f101
target E-b1012 = V-f101
target E-c0110 = V-f011
target E-b0111 = V-f011
target E-b0112 = V-f011

first : Triangle → Edge
first F-t00001 = E-a0001
first F-t00002 = E-a0002
first F-t00010 = E-a1000
first F-t00012 = E-a1002
first F-t00020 = E-a2000
first F-t00021 = E-a2001
first F-t10001 = E-a0001
first F-t10002 = E-a0002
first F-t10012 = E-a1102
first F-t10021 = E-a2101
first F-t01002 = E-a0102
first F-t01010 = E-a1000
first F-t01012 = E-a1002
first F-t01020 = E-a2010
first F-t11002 = E-a0102
first F-t11012 = E-a1102
first F-t00101 = E-a0011
first F-t00110 = E-a1010
first F-t00120 = E-a2000
first F-t00121 = E-a2001
first F-t10101 = E-a0011
first F-t10121 = E-a2101
first F-t01110 = E-a1010
first F-t01120 = E-a2010

last : Triangle → Edge
last F-t00001 = E-b0000
last F-t00002 = E-b0000
last F-t00010 = E-b0001
last F-t00012 = E-b0001
last F-t00020 = E-b0002
last F-t00021 = E-b0002
last F-t10001 = E-b1000
last F-t10002 = E-b1000
last F-t10012 = E-b1001
last F-t10021 = E-b1002
last F-t01002 = E-b0100
last F-t01010 = E-b0101
last F-t01012 = E-b0101
last F-t01020 = E-b0102
last F-t11002 = E-b1100
last F-t11012 = E-b1101
last F-t00101 = E-b0010
last F-t00110 = E-b0011
last F-t00120 = E-b0012
last F-t00121 = E-b0012
last F-t10101 = E-b1010
last F-t10121 = E-b1012
last F-t01110 = E-b0111
last F-t01120 = E-b0112

long : Triangle → Edge
long F-t00001 = E-c0001
long F-t00002 = E-c0002
long F-t00010 = E-c0000
long F-t00012 = E-c0002
long F-t00020 = E-c0000
long F-t00021 = E-c0001
long F-t10001 = E-c1001
long F-t10002 = E-c1002
long F-t10012 = E-c1002
long F-t10021 = E-c1001
long F-t01002 = E-c0102
long F-t01010 = E-c0100
long F-t01012 = E-c0102
long F-t01020 = E-c0100
long F-t11002 = E-c1102
long F-t11012 = E-c1102
long F-t00101 = E-c0011
long F-t00110 = E-c0010
long F-t00120 = E-c0010
long F-t00121 = E-c0011
long F-t10101 = E-c1011
long F-t10121 = E-c1011
long F-t01110 = E-c0110
long F-t01120 = E-c0110

presentation : P.Presentation ℓ-zero
P.Presentation.Vertex presentation = Vertex
P.Presentation.Edge presentation = Edge
P.Presentation.Triangle presentation = Triangle
P.Presentation.source presentation = source
P.Presentation.target presentation = target
P.Presentation.first presentation = first
P.Presentation.last presentation = last
P.Presentation.long presentation = long
P.Presentation.endpoint₀₁ presentation F-t00001 = refl
P.Presentation.endpoint₀₁ presentation F-t00002 = refl
P.Presentation.endpoint₀₁ presentation F-t00010 = refl
P.Presentation.endpoint₀₁ presentation F-t00012 = refl
P.Presentation.endpoint₀₁ presentation F-t00020 = refl
P.Presentation.endpoint₀₁ presentation F-t00021 = refl
P.Presentation.endpoint₀₁ presentation F-t10001 = refl
P.Presentation.endpoint₀₁ presentation F-t10002 = refl
P.Presentation.endpoint₀₁ presentation F-t10012 = refl
P.Presentation.endpoint₀₁ presentation F-t10021 = refl
P.Presentation.endpoint₀₁ presentation F-t01002 = refl
P.Presentation.endpoint₀₁ presentation F-t01010 = refl
P.Presentation.endpoint₀₁ presentation F-t01012 = refl
P.Presentation.endpoint₀₁ presentation F-t01020 = refl
P.Presentation.endpoint₀₁ presentation F-t11002 = refl
P.Presentation.endpoint₀₁ presentation F-t11012 = refl
P.Presentation.endpoint₀₁ presentation F-t00101 = refl
P.Presentation.endpoint₀₁ presentation F-t00110 = refl
P.Presentation.endpoint₀₁ presentation F-t00120 = refl
P.Presentation.endpoint₀₁ presentation F-t00121 = refl
P.Presentation.endpoint₀₁ presentation F-t10101 = refl
P.Presentation.endpoint₀₁ presentation F-t10121 = refl
P.Presentation.endpoint₀₁ presentation F-t01110 = refl
P.Presentation.endpoint₀₁ presentation F-t01120 = refl
P.Presentation.endpoint₁₂ presentation F-t00001 = refl
P.Presentation.endpoint₁₂ presentation F-t00002 = refl
P.Presentation.endpoint₁₂ presentation F-t00010 = refl
P.Presentation.endpoint₁₂ presentation F-t00012 = refl
P.Presentation.endpoint₁₂ presentation F-t00020 = refl
P.Presentation.endpoint₁₂ presentation F-t00021 = refl
P.Presentation.endpoint₁₂ presentation F-t10001 = refl
P.Presentation.endpoint₁₂ presentation F-t10002 = refl
P.Presentation.endpoint₁₂ presentation F-t10012 = refl
P.Presentation.endpoint₁₂ presentation F-t10021 = refl
P.Presentation.endpoint₁₂ presentation F-t01002 = refl
P.Presentation.endpoint₁₂ presentation F-t01010 = refl
P.Presentation.endpoint₁₂ presentation F-t01012 = refl
P.Presentation.endpoint₁₂ presentation F-t01020 = refl
P.Presentation.endpoint₁₂ presentation F-t11002 = refl
P.Presentation.endpoint₁₂ presentation F-t11012 = refl
P.Presentation.endpoint₁₂ presentation F-t00101 = refl
P.Presentation.endpoint₁₂ presentation F-t00110 = refl
P.Presentation.endpoint₁₂ presentation F-t00120 = refl
P.Presentation.endpoint₁₂ presentation F-t00121 = refl
P.Presentation.endpoint₁₂ presentation F-t10101 = refl
P.Presentation.endpoint₁₂ presentation F-t10121 = refl
P.Presentation.endpoint₁₂ presentation F-t01110 = refl
P.Presentation.endpoint₁₂ presentation F-t01120 = refl
P.Presentation.endpoint₂₃ presentation F-t00001 = refl
P.Presentation.endpoint₂₃ presentation F-t00002 = refl
P.Presentation.endpoint₂₃ presentation F-t00010 = refl
P.Presentation.endpoint₂₃ presentation F-t00012 = refl
P.Presentation.endpoint₂₃ presentation F-t00020 = refl
P.Presentation.endpoint₂₃ presentation F-t00021 = refl
P.Presentation.endpoint₂₃ presentation F-t10001 = refl
P.Presentation.endpoint₂₃ presentation F-t10002 = refl
P.Presentation.endpoint₂₃ presentation F-t10012 = refl
P.Presentation.endpoint₂₃ presentation F-t10021 = refl
P.Presentation.endpoint₂₃ presentation F-t01002 = refl
P.Presentation.endpoint₂₃ presentation F-t01010 = refl
P.Presentation.endpoint₂₃ presentation F-t01012 = refl
P.Presentation.endpoint₂₃ presentation F-t01020 = refl
P.Presentation.endpoint₂₃ presentation F-t11002 = refl
P.Presentation.endpoint₂₃ presentation F-t11012 = refl
P.Presentation.endpoint₂₃ presentation F-t00101 = refl
P.Presentation.endpoint₂₃ presentation F-t00110 = refl
P.Presentation.endpoint₂₃ presentation F-t00120 = refl
P.Presentation.endpoint₂₃ presentation F-t00121 = refl
P.Presentation.endpoint₂₃ presentation F-t10101 = refl
P.Presentation.endpoint₂₃ presentation F-t10121 = refl
P.Presentation.endpoint₂₃ presentation F-t01110 = refl
P.Presentation.endpoint₂₃ presentation F-t01120 = refl

Cap : Type
Cap = P.Realization presentation

root : Cap
root = Pushout.inl (P.point V-v00)
