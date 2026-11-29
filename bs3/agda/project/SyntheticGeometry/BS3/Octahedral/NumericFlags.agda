{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericFlags where

-- Generated from the explicit FlagDisk.v labels and incidence table.
-- Every point, path and chamber is retained; no truncation is imposed.
open import Cubical.Foundations.Prelude

data NumericFlags : Type₀ where
  v00 : NumericFlags
  v01 : NumericFlags
  v10 : NumericFlags
  v11 : NumericFlags
  v20 : NumericFlags
  v21 : NumericFlags
  e000 : NumericFlags
  e001 : NumericFlags
  e010 : NumericFlags
  e011 : NumericFlags
  e100 : NumericFlags
  e101 : NumericFlags
  e110 : NumericFlags
  e111 : NumericFlags
  e200 : NumericFlags
  e201 : NumericFlags
  e210 : NumericFlags
  e211 : NumericFlags
  f000 : NumericFlags
  f100 : NumericFlags
  f010 : NumericFlags
  f110 : NumericFlags
  f001 : NumericFlags
  f101 : NumericFlags
  f011 : NumericFlags
  f111 : NumericFlags
  a0001 : v10 ≡ e000
  a0002 : v20 ≡ e000
  a0011 : v10 ≡ e001
  a0012 : v21 ≡ e001
  a0101 : v11 ≡ e010
  a0102 : v20 ≡ e010
  a0111 : v11 ≡ e011
  a0112 : v21 ≡ e011
  a1000 : v00 ≡ e100
  a1002 : v20 ≡ e100
  a1010 : v00 ≡ e101
  a1012 : v21 ≡ e101
  a1100 : v01 ≡ e110
  a1102 : v20 ≡ e110
  a1110 : v01 ≡ e111
  a1112 : v21 ≡ e111
  a2000 : v00 ≡ e200
  a2001 : v10 ≡ e200
  a2010 : v00 ≡ e201
  a2011 : v11 ≡ e201
  a2100 : v01 ≡ e210
  a2101 : v10 ≡ e210
  a2110 : v01 ≡ e211
  a2111 : v11 ≡ e211
  b0000 : e000 ≡ f000
  c0000 : v00 ≡ f000
  b0001 : e100 ≡ f000
  c0001 : v10 ≡ f000
  b0002 : e200 ≡ f000
  c0002 : v20 ≡ f000
  b1000 : e000 ≡ f100
  c1000 : v01 ≡ f100
  b1001 : e110 ≡ f100
  c1001 : v10 ≡ f100
  b1002 : e210 ≡ f100
  c1002 : v20 ≡ f100
  b0100 : e010 ≡ f010
  c0100 : v00 ≡ f010
  b0101 : e100 ≡ f010
  c0101 : v11 ≡ f010
  b0102 : e201 ≡ f010
  c0102 : v20 ≡ f010
  b1100 : e010 ≡ f110
  c1100 : v01 ≡ f110
  b1101 : e110 ≡ f110
  c1101 : v11 ≡ f110
  b1102 : e211 ≡ f110
  c1102 : v20 ≡ f110
  b0010 : e001 ≡ f001
  c0010 : v00 ≡ f001
  b0011 : e101 ≡ f001
  c0011 : v10 ≡ f001
  b0012 : e200 ≡ f001
  c0012 : v21 ≡ f001
  b1010 : e001 ≡ f101
  c1010 : v01 ≡ f101
  b1011 : e111 ≡ f101
  c1011 : v10 ≡ f101
  b1012 : e210 ≡ f101
  c1012 : v21 ≡ f101
  b0110 : e011 ≡ f011
  c0110 : v00 ≡ f011
  b0111 : e101 ≡ f011
  c0111 : v11 ≡ f011
  b0112 : e201 ≡ f011
  c0112 : v21 ≡ f011
  b1110 : e011 ≡ f111
  c1110 : v01 ≡ f111
  b1111 : e111 ≡ f111
  c1111 : v11 ≡ f111
  b1112 : e211 ≡ f111
  c1112 : v21 ≡ f111
  t00001 : Square a0001 c0001 refl b0000
  t00002 : Square a0002 c0002 refl b0000
  t00010 : Square a1000 c0000 refl b0001
  t00012 : Square a1002 c0002 refl b0001
  t00020 : Square a2000 c0000 refl b0002
  t00021 : Square a2001 c0001 refl b0002
  t10001 : Square a0001 c1001 refl b1000
  t10002 : Square a0002 c1002 refl b1000
  t10010 : Square a1100 c1000 refl b1001
  t10012 : Square a1102 c1002 refl b1001
  t10020 : Square a2100 c1000 refl b1002
  t10021 : Square a2101 c1001 refl b1002
  t01001 : Square a0101 c0101 refl b0100
  t01002 : Square a0102 c0102 refl b0100
  t01010 : Square a1000 c0100 refl b0101
  t01012 : Square a1002 c0102 refl b0101
  t01020 : Square a2010 c0100 refl b0102
  t01021 : Square a2011 c0101 refl b0102
  t11001 : Square a0101 c1101 refl b1100
  t11002 : Square a0102 c1102 refl b1100
  t11010 : Square a1100 c1100 refl b1101
  t11012 : Square a1102 c1102 refl b1101
  t11020 : Square a2110 c1100 refl b1102
  t11021 : Square a2111 c1101 refl b1102
  t00101 : Square a0011 c0011 refl b0010
  t00102 : Square a0012 c0012 refl b0010
  t00110 : Square a1010 c0010 refl b0011
  t00112 : Square a1012 c0012 refl b0011
  t00120 : Square a2000 c0010 refl b0012
  t00121 : Square a2001 c0011 refl b0012
  t10101 : Square a0011 c1011 refl b1010
  t10102 : Square a0012 c1012 refl b1010
  t10110 : Square a1110 c1010 refl b1011
  t10112 : Square a1112 c1012 refl b1011
  t10120 : Square a2100 c1010 refl b1012
  t10121 : Square a2101 c1011 refl b1012
  t01101 : Square a0111 c0111 refl b0110
  t01102 : Square a0112 c0112 refl b0110
  t01110 : Square a1010 c0110 refl b0111
  t01112 : Square a1012 c0112 refl b0111
  t01120 : Square a2010 c0110 refl b0112
  t01121 : Square a2011 c0111 refl b0112
  t11101 : Square a0111 c1111 refl b1110
  t11102 : Square a0112 c1112 refl b1110
  t11110 : Square a1110 c1110 refl b1111
  t11112 : Square a1112 c1112 refl b1111
  t11120 : Square a2110 c1110 refl b1112
  t11121 : Square a2111 c1111 refl b1112
