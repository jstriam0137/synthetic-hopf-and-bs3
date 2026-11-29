{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericDiskCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.Data.Sum as Sum
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.NumericPresentation as N
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells
open import SyntheticGeometry.BS3.Cellular.SelectedConeCells
open import SyntheticGeometry.BS3.Octahedral.NumericDiskLabels

private
  variable ℓ : Level

DiskCode : (Y : Type ℓ) → Type ℓ
DiskCode Y =
  Σ[ xv00 ∈ Y ]
  Σ[ za1000 ∈ (Σ[ x ∈ Y ] xv00 ≡ x) ]
  let xe100 = fst za1000; pa1000 = snd za1000 in
  Σ[ za1002 ∈ (Σ[ x ∈ Y ] x ≡ xe100) ]
  let xv20 = fst za1002; pa1002 = snd za1002 in
  Σ[ za0002 ∈ (Σ[ x ∈ Y ] xv20 ≡ x) ]
  let xe000 = fst za0002; pa0002 = snd za0002 in
  Σ[ za0001 ∈ (Σ[ x ∈ Y ] x ≡ xe000) ]
  let xv10 = fst za0001; pa0001 = snd za0001 in
  Σ[ za0011 ∈ (Σ[ x ∈ Y ] xv10 ≡ x) ]
  let xe001 = fst za0011; pa0011 = snd za0011 in
  Σ[ za0012 ∈ (Σ[ x ∈ Y ] x ≡ xe001) ]
  let xv21 = fst za0012; pa0012 = snd za0012 in
  Σ[ za0102 ∈ (Σ[ x ∈ Y ] xv20 ≡ x) ]
  let xe010 = fst za0102; pa0102 = snd za0102 in
  Σ[ za0101 ∈ (Σ[ x ∈ Y ] x ≡ xe010) ]
  let xv11 = fst za0101; pa0101 = snd za0101 in
  Σ[ za0111 ∈ (Σ[ x ∈ Y ] xv11 ≡ x) ]
  let xe011 = fst za0111; pa0111 = snd za0111 in
  Σ[ za1010 ∈ (Σ[ x ∈ Y ] xv00 ≡ x) ]
  let xe101 = fst za1010; pa1010 = snd za1010 in
  Σ[ za1102 ∈ (Σ[ x ∈ Y ] xv20 ≡ x) ]
  let xe110 = fst za1102; pa1102 = snd za1102 in
  Σ[ za1100 ∈ (Σ[ x ∈ Y ] x ≡ xe110) ]
  let xv01 = fst za1100; pa1100 = snd za1100 in
  Σ[ za1110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe111 = fst za1110; pa1110 = snd za1110 in
  Σ[ za2000 ∈ (Σ[ x ∈ Y ] xv00 ≡ x) ]
  let xe200 = fst za2000; pa2000 = snd za2000 in
  Σ[ za2010 ∈ (Σ[ x ∈ Y ] xv00 ≡ x) ]
  let xe201 = fst za2010; pa2010 = snd za2010 in
  Σ[ za2100 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe210 = fst za2100; pa2100 = snd za2100 in
  Σ[ za2110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe211 = fst za2110; pa2110 = snd za2110 in
  Σ[ zb0000 ∈ (Σ[ x ∈ Y ] xe000 ≡ x) ]
  let xf000 = fst zb0000; pb0000 = snd zb0000 in
  Σ[ zb1000 ∈ (Σ[ x ∈ Y ] xe000 ≡ x) ]
  let xf100 = fst zb1000; pb1000 = snd zb1000 in
  Σ[ zb0100 ∈ (Σ[ x ∈ Y ] xe010 ≡ x) ]
  let xf010 = fst zb0100; pb0100 = snd zb0100 in
  Σ[ zb1100 ∈ (Σ[ x ∈ Y ] xe010 ≡ x) ]
  let xf110 = fst zb1100; pb1100 = snd zb1100 in
  Σ[ zb0010 ∈ (Σ[ x ∈ Y ] xe001 ≡ x) ]
  let xf001 = fst zb0010; pb0010 = snd zb0010 in
  Σ[ zb1010 ∈ (Σ[ x ∈ Y ] xe001 ≡ x) ]
  let xf101 = fst zb1010; pb1010 = snd zb1010 in
  Σ[ zb0110 ∈ (Σ[ x ∈ Y ] xe011 ≡ x) ]
  let xf011 = fst zb0110; pb0110 = snd zb0110 in
  Σ[ zb1110 ∈ (Σ[ x ∈ Y ] xe011 ≡ x) ]
  let xf111 = fst zb1110; pb1110 = snd zb1110 in
  Σ[ zc0102 ∈ LongPair pa0102 pb0100 ]
  let pc0102 = fst zc0102; qt01002 = snd zc0102 in
  Σ[ zb0101 ∈ LastPair pa1002 pc0102 ]
  let pb0101 = fst zb0101; qt01012 = snd zb0101 in
  Σ[ zc0100 ∈ LongPair pa1000 pb0101 ]
  let pc0100 = fst zc0100; qt01010 = snd zc0100 in
  Σ[ zb0102 ∈ LastPair pa2010 pc0100 ]
  let pb0102 = fst zb0102; qt01020 = snd zb0102 in
  Σ[ zc0101 ∈ LongPair pa0101 pb0100 ]
  let pc0101 = fst zc0101; qt01001 = snd zc0101 in
  Σ[ za2011 ∈ FirstPair pb0102 pc0101 ]
  let pa2011 = fst za2011; qt01021 = snd za2011 in
  Σ[ zc0111 ∈ LongPair pa0111 pb0110 ]
  let pc0111 = fst zc0111; qt01101 = snd zc0111 in
  Σ[ zb0112 ∈ LastPair pa2011 pc0111 ]
  let pb0112 = fst zb0112; qt01121 = snd zb0112 in
  Σ[ zc0110 ∈ LongPair pa2010 pb0112 ]
  let pc0110 = fst zc0110; qt01120 = snd zc0110 in
  Σ[ zb0111 ∈ LastPair pa1010 pc0110 ]
  let pb0111 = fst zb0111; qt01110 = snd zb0111 in
  Σ[ zc1002 ∈ LongPair pa0002 pb1000 ]
  let pc1002 = fst zc1002; qt10002 = snd zc1002 in
  Σ[ zb1001 ∈ LastPair pa1102 pc1002 ]
  let pb1001 = fst zb1001; qt10012 = snd zb1001 in
  Σ[ zc1000 ∈ LongPair pa1100 pb1001 ]
  let pc1000 = fst zc1000; qt10010 = snd zc1000 in
  Σ[ zb1002 ∈ LastPair pa2100 pc1000 ]
  let pb1002 = fst zb1002; qt10020 = snd zb1002 in
  Σ[ zc1001 ∈ LongPair pa0001 pb1000 ]
  let pc1001 = fst zc1001; qt10001 = snd zc1001 in
  Σ[ za2101 ∈ FirstPair pb1002 pc1001 ]
  let pa2101 = fst za2101; qt10021 = snd za2101 in
  Σ[ zc1011 ∈ LongPair pa0011 pb1010 ]
  let pc1011 = fst zc1011; qt10101 = snd zc1011 in
  Σ[ zb1012 ∈ LastPair pa2101 pc1011 ]
  let pb1012 = fst zb1012; qt10121 = snd zb1012 in
  Σ[ zc1010 ∈ LongPair pa2100 pb1012 ]
  let pc1010 = fst zc1010; qt10120 = snd zc1010 in
  Σ[ zb1011 ∈ LastPair pa1110 pc1010 ]
  let pb1011 = fst zb1011; qt10110 = snd zb1011 in
  Σ[ zc1012 ∈ LongPair pa0012 pb1010 ]
  let pc1012 = fst zc1012; qt10102 = snd zc1012 in
  Σ[ za1112 ∈ FirstPair pb1011 pc1012 ]
  let pa1112 = fst za1112; qt10112 = snd za1112 in
  Σ[ zc1102 ∈ LongPair pa0102 pb1100 ]
  let pc1102 = fst zc1102; qt11002 = snd zc1102 in
  Σ[ zb1101 ∈ LastPair pa1102 pc1102 ]
  let pb1101 = fst zb1101; qt11012 = snd zb1101 in
  Σ[ zc1100 ∈ LongPair pa1100 pb1101 ]
  let pc1100 = fst zc1100; qt11010 = snd zc1100 in
  Σ[ zb1102 ∈ LastPair pa2110 pc1100 ]
  let pb1102 = fst zb1102; qt11020 = snd zb1102 in
  Σ[ zc1101 ∈ LongPair pa0101 pb1100 ]
  let pc1101 = fst zc1101; qt11001 = snd zc1101 in
  Σ[ za2111 ∈ FirstPair pb1102 pc1101 ]
  let pa2111 = fst za2111; qt11021 = snd za2111 in
  Σ[ zc1111 ∈ LongPair pa0111 pb1110 ]
  let pc1111 = fst zc1111; qt11101 = snd zc1111 in
  Σ[ zb1112 ∈ LastPair pa2111 pc1111 ]
  let pb1112 = fst zb1112; qt11121 = snd zb1112 in
  Σ[ zc1110 ∈ LongPair pa2110 pb1112 ]
  let pc1110 = fst zc1110; qt11120 = snd zc1110 in
  Σ[ zb1111 ∈ LastPair pa1110 pc1110 ]
  let pb1111 = fst zb1111; qt11110 = snd zb1111 in
  Σ[ zc1112 ∈ LongPair pa1112 pb1111 ]
  let pc1112 = fst zc1112; qt11112 = snd zc1112 in
  Σ[ za0112 ∈ FirstPair pb1110 pc1112 ]
  let pa0112 = fst za0112; qt11102 = snd za0112 in
  Σ[ zc0112 ∈ LongPair pa0112 pb0110 ]
  let pc0112 = fst zc0112; qt01102 = snd zc0112 in
  Σ[ za1012 ∈ FirstPair pb0111 pc0112 ]
  let pa1012 = fst za1012; qt01112 = snd za1012 in
  Σ[ zc0012 ∈ LongPair pa0012 pb0010 ]
  let pc0012 = fst zc0012; qt00102 = snd zc0012 in
  Σ[ zb0011 ∈ LastPair pa1012 pc0012 ]
  let pb0011 = fst zb0011; qt00112 = snd zb0011 in
  Σ[ zc0010 ∈ LongPair pa1010 pb0011 ]
  let pc0010 = fst zc0010; qt00110 = snd zc0010 in
  Σ[ zb0012 ∈ LastPair pa2000 pc0010 ]
  let pb0012 = fst zb0012; qt00120 = snd zb0012 in
  Σ[ zc0011 ∈ LongPair pa0011 pb0010 ]
  let pc0011 = fst zc0011; qt00101 = snd zc0011 in
  Σ[ za2001 ∈ FirstPair pb0012 pc0011 ]
  let pa2001 = fst za2001; qt00121 = snd za2001 in
  Σ[ zc0002 ∈ LongPair pa0002 pb0000 ]
  let pc0002 = fst zc0002; qt00002 = snd zc0002 in
  Σ[ zb0001 ∈ LastPair pa1002 pc0002 ]
  let pb0001 = fst zb0001; qt00012 = snd zb0001 in
  Σ[ zc0000 ∈ LongPair pa1000 pb0001 ]
  let pc0000 = fst zc0000; qt00010 = snd zc0000 in
  Σ[ zb0002 ∈ LastPair pa2000 pc0000 ]
  let pb0002 = fst zb0002; qt00020 = snd zb0002 in
  Σ[ zc0001 ∈ LongPair pa2001 pb0002 ]
  let pc0001 = fst zc0001; qt00021 = snd zc0001 in
  Unit

module Cells {ℓ : Level} (Y : Type ℓ) where
  module M = Disk.Maps Y

  vertices : DiskCode Y → N.Vertex → Y
  vertices (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe110 , pa1102) , (xv01 , pa1100) , (xe111 , pa1110) , (xe200 , pa2000) , (xe201 , pa2010) , (xe210 , pa2100) , (xe211 , pa2110) , (xf000 , pb0000) , (xf100 , pb1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pc0101 , qt01001) , (pa2011 , qt01021) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc1002 , qt10002) , (pb1001 , qt10012) , (pc1000 , qt10010) , (pb1002 , qt10020) , (pc1001 , qt10001) , (pa2101 , qt10021) , (pc1011 , qt10101) , (pb1012 , qt10121) , (pc1010 , qt10120) , (pb1011 , qt10110) , (pc1012 , qt10102) , (pa1112 , qt10112) , (pc1102 , qt11002) , (pb1101 , qt11012) , (pc1100 , qt11010) , (pb1102 , qt11020) , (pc1101 , qt11001) , (pa2111 , qt11021) , (pc1111 , qt11101) , (pb1112 , qt11121) , (pc1110 , qt11120) , (pb1111 , qt11110) , (pc1112 , qt11112) , (pa0112 , qt11102) , (pc0112 , qt01102) , (pa1012 , qt01112) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc0010 , qt00110) , (pb0012 , qt00120) , (pc0011 , qt00101) , (pa2001 , qt00121) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pc0001 , qt00021) , tt) = λ
    { N.V-v00 → xv00
    ; N.V-v01 → xv01
    ; N.V-v10 → xv10
    ; N.V-v11 → xv11
    ; N.V-v20 → xv20
    ; N.V-v21 → xv21
    ; N.V-e000 → xe000
    ; N.V-e001 → xe001
    ; N.V-e010 → xe010
    ; N.V-e011 → xe011
    ; N.V-e100 → xe100
    ; N.V-e101 → xe101
    ; N.V-e110 → xe110
    ; N.V-e111 → xe111
    ; N.V-e200 → xe200
    ; N.V-e201 → xe201
    ; N.V-e210 → xe210
    ; N.V-e211 → xe211
    ; N.V-f000 → xf000
    ; N.V-f100 → xf100
    ; N.V-f010 → xf010
    ; N.V-f110 → xf110
    ; N.V-f001 → xf001
    ; N.V-f101 → xf101
    ; N.V-f011 → xf011
    ; N.V-f111 → xf111
    }

  edges : (d : DiskCode Y) (e : N.Edge) → vertices d (N.source e) ≡ vertices d (N.target e)
  edges (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe110 , pa1102) , (xv01 , pa1100) , (xe111 , pa1110) , (xe200 , pa2000) , (xe201 , pa2010) , (xe210 , pa2100) , (xe211 , pa2110) , (xf000 , pb0000) , (xf100 , pb1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pc0101 , qt01001) , (pa2011 , qt01021) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc1002 , qt10002) , (pb1001 , qt10012) , (pc1000 , qt10010) , (pb1002 , qt10020) , (pc1001 , qt10001) , (pa2101 , qt10021) , (pc1011 , qt10101) , (pb1012 , qt10121) , (pc1010 , qt10120) , (pb1011 , qt10110) , (pc1012 , qt10102) , (pa1112 , qt10112) , (pc1102 , qt11002) , (pb1101 , qt11012) , (pc1100 , qt11010) , (pb1102 , qt11020) , (pc1101 , qt11001) , (pa2111 , qt11021) , (pc1111 , qt11101) , (pb1112 , qt11121) , (pc1110 , qt11120) , (pb1111 , qt11110) , (pc1112 , qt11112) , (pa0112 , qt11102) , (pc0112 , qt01102) , (pa1012 , qt01112) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc0010 , qt00110) , (pb0012 , qt00120) , (pc0011 , qt00101) , (pa2001 , qt00121) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pc0001 , qt00021) , tt) = λ
    { N.E-a0001 → pa0001
    ; N.E-a0002 → pa0002
    ; N.E-a0011 → pa0011
    ; N.E-a0012 → pa0012
    ; N.E-a0101 → pa0101
    ; N.E-a0102 → pa0102
    ; N.E-a0111 → pa0111
    ; N.E-a0112 → pa0112
    ; N.E-a1000 → pa1000
    ; N.E-a1002 → pa1002
    ; N.E-a1010 → pa1010
    ; N.E-a1012 → pa1012
    ; N.E-a1100 → pa1100
    ; N.E-a1102 → pa1102
    ; N.E-a1110 → pa1110
    ; N.E-a1112 → pa1112
    ; N.E-a2000 → pa2000
    ; N.E-a2001 → pa2001
    ; N.E-a2010 → pa2010
    ; N.E-a2011 → pa2011
    ; N.E-a2100 → pa2100
    ; N.E-a2101 → pa2101
    ; N.E-a2110 → pa2110
    ; N.E-a2111 → pa2111
    ; N.E-b0000 → pb0000
    ; N.E-c0000 → pc0000
    ; N.E-b0001 → pb0001
    ; N.E-c0001 → pc0001
    ; N.E-b0002 → pb0002
    ; N.E-c0002 → pc0002
    ; N.E-b1000 → pb1000
    ; N.E-c1000 → pc1000
    ; N.E-b1001 → pb1001
    ; N.E-c1001 → pc1001
    ; N.E-b1002 → pb1002
    ; N.E-c1002 → pc1002
    ; N.E-b0100 → pb0100
    ; N.E-c0100 → pc0100
    ; N.E-b0101 → pb0101
    ; N.E-c0101 → pc0101
    ; N.E-b0102 → pb0102
    ; N.E-c0102 → pc0102
    ; N.E-b1100 → pb1100
    ; N.E-c1100 → pc1100
    ; N.E-b1101 → pb1101
    ; N.E-c1101 → pc1101
    ; N.E-b1102 → pb1102
    ; N.E-c1102 → pc1102
    ; N.E-b0010 → pb0010
    ; N.E-c0010 → pc0010
    ; N.E-b0011 → pb0011
    ; N.E-c0011 → pc0011
    ; N.E-b0012 → pb0012
    ; N.E-c0012 → pc0012
    ; N.E-b1010 → pb1010
    ; N.E-c1010 → pc1010
    ; N.E-b1011 → pb1011
    ; N.E-c1011 → pc1011
    ; N.E-b1012 → pb1012
    ; N.E-c1012 → pc1012
    ; N.E-b0110 → pb0110
    ; N.E-c0110 → pc0110
    ; N.E-b0111 → pb0111
    ; N.E-c0111 → pc0111
    ; N.E-b0112 → pb0112
    ; N.E-c0112 → pc0112
    ; N.E-b1110 → pb1110
    ; N.E-c1110 → pc1110
    ; N.E-b1111 → pb1111
    ; N.E-c1111 → pc1111
    ; N.E-b1112 → pb1112
    ; N.E-c1112 → pc1112
    }

  chambers : (d : DiskCode Y) (t : DiskTriangle) → M.M.Word (vertices d , edges d) (disk-label t) ≡ refl
  chambers (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe110 , pa1102) , (xv01 , pa1100) , (xe111 , pa1110) , (xe200 , pa2000) , (xe201 , pa2010) , (xe210 , pa2100) , (xe211 , pa2110) , (xf000 , pb0000) , (xf100 , pb1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pc0101 , qt01001) , (pa2011 , qt01021) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc1002 , qt10002) , (pb1001 , qt10012) , (pc1000 , qt10010) , (pb1002 , qt10020) , (pc1001 , qt10001) , (pa2101 , qt10021) , (pc1011 , qt10101) , (pb1012 , qt10121) , (pc1010 , qt10120) , (pb1011 , qt10110) , (pc1012 , qt10102) , (pa1112 , qt10112) , (pc1102 , qt11002) , (pb1101 , qt11012) , (pc1100 , qt11010) , (pb1102 , qt11020) , (pc1101 , qt11001) , (pa2111 , qt11021) , (pc1111 , qt11101) , (pb1112 , qt11121) , (pc1110 , qt11120) , (pb1111 , qt11110) , (pc1112 , qt11112) , (pa0112 , qt11102) , (pc0112 , qt01102) , (pa1012 , qt01112) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc0010 , qt00110) , (pb0012 , qt00120) , (pc0011 , qt00101) , (pa2001 , qt00121) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pc0001 , qt00021) , tt) = λ
    { D-t00002 → fst (triangle-square-equiv pa0002 pb0000 pc0002) qt00002
    ; D-t00010 → fst (triangle-square-equiv pa1000 pb0001 pc0000) qt00010
    ; D-t00012 → fst (triangle-square-equiv pa1002 pb0001 pc0002) qt00012
    ; D-t00020 → fst (triangle-square-equiv pa2000 pb0002 pc0000) qt00020
    ; D-t00021 → fst (triangle-square-equiv pa2001 pb0002 pc0001) qt00021
    ; D-t10001 → fst (triangle-square-equiv pa0001 pb1000 pc1001) qt10001
    ; D-t10002 → fst (triangle-square-equiv pa0002 pb1000 pc1002) qt10002
    ; D-t10010 → fst (triangle-square-equiv pa1100 pb1001 pc1000) qt10010
    ; D-t10012 → fst (triangle-square-equiv pa1102 pb1001 pc1002) qt10012
    ; D-t10020 → fst (triangle-square-equiv pa2100 pb1002 pc1000) qt10020
    ; D-t10021 → fst (triangle-square-equiv pa2101 pb1002 pc1001) qt10021
    ; D-t01001 → fst (triangle-square-equiv pa0101 pb0100 pc0101) qt01001
    ; D-t01002 → fst (triangle-square-equiv pa0102 pb0100 pc0102) qt01002
    ; D-t01010 → fst (triangle-square-equiv pa1000 pb0101 pc0100) qt01010
    ; D-t01012 → fst (triangle-square-equiv pa1002 pb0101 pc0102) qt01012
    ; D-t01020 → fst (triangle-square-equiv pa2010 pb0102 pc0100) qt01020
    ; D-t01021 → fst (triangle-square-equiv pa2011 pb0102 pc0101) qt01021
    ; D-t11001 → fst (triangle-square-equiv pa0101 pb1100 pc1101) qt11001
    ; D-t11002 → fst (triangle-square-equiv pa0102 pb1100 pc1102) qt11002
    ; D-t11010 → fst (triangle-square-equiv pa1100 pb1101 pc1100) qt11010
    ; D-t11012 → fst (triangle-square-equiv pa1102 pb1101 pc1102) qt11012
    ; D-t11020 → fst (triangle-square-equiv pa2110 pb1102 pc1100) qt11020
    ; D-t11021 → fst (triangle-square-equiv pa2111 pb1102 pc1101) qt11021
    ; D-t00101 → fst (triangle-square-equiv pa0011 pb0010 pc0011) qt00101
    ; D-t00102 → fst (triangle-square-equiv pa0012 pb0010 pc0012) qt00102
    ; D-t00110 → fst (triangle-square-equiv pa1010 pb0011 pc0010) qt00110
    ; D-t00112 → fst (triangle-square-equiv pa1012 pb0011 pc0012) qt00112
    ; D-t00120 → fst (triangle-square-equiv pa2000 pb0012 pc0010) qt00120
    ; D-t00121 → fst (triangle-square-equiv pa2001 pb0012 pc0011) qt00121
    ; D-t10101 → fst (triangle-square-equiv pa0011 pb1010 pc1011) qt10101
    ; D-t10102 → fst (triangle-square-equiv pa0012 pb1010 pc1012) qt10102
    ; D-t10110 → fst (triangle-square-equiv pa1110 pb1011 pc1010) qt10110
    ; D-t10112 → fst (triangle-square-equiv pa1112 pb1011 pc1012) qt10112
    ; D-t10120 → fst (triangle-square-equiv pa2100 pb1012 pc1010) qt10120
    ; D-t10121 → fst (triangle-square-equiv pa2101 pb1012 pc1011) qt10121
    ; D-t01101 → fst (triangle-square-equiv pa0111 pb0110 pc0111) qt01101
    ; D-t01102 → fst (triangle-square-equiv pa0112 pb0110 pc0112) qt01102
    ; D-t01110 → fst (triangle-square-equiv pa1010 pb0111 pc0110) qt01110
    ; D-t01112 → fst (triangle-square-equiv pa1012 pb0111 pc0112) qt01112
    ; D-t01120 → fst (triangle-square-equiv pa2010 pb0112 pc0110) qt01120
    ; D-t01121 → fst (triangle-square-equiv pa2011 pb0112 pc0111) qt01121
    ; D-t11101 → fst (triangle-square-equiv pa0111 pb1110 pc1111) qt11101
    ; D-t11102 → fst (triangle-square-equiv pa0112 pb1110 pc1112) qt11102
    ; D-t11110 → fst (triangle-square-equiv pa1110 pb1111 pc1110) qt11110
    ; D-t11112 → fst (triangle-square-equiv pa1112 pb1111 pc1112) qt11112
    ; D-t11120 → fst (triangle-square-equiv pa2110 pb1112 pc1110) qt11120
    ; D-t11121 → fst (triangle-square-equiv pa2111 pb1112 pc1111) qt11121
    }

  encode : M.Cells → DiskCode Y
  encode ((v , e) , h) =
    v N.V-v00 ,
    (v N.V-e100 , e N.E-a1000) ,
    (v N.V-v20 , e N.E-a1002) ,
    (v N.V-e000 , e N.E-a0002) ,
    (v N.V-v10 , e N.E-a0001) ,
    (v N.V-e001 , e N.E-a0011) ,
    (v N.V-v21 , e N.E-a0012) ,
    (v N.V-e010 , e N.E-a0102) ,
    (v N.V-v11 , e N.E-a0101) ,
    (v N.V-e011 , e N.E-a0111) ,
    (v N.V-e101 , e N.E-a1010) ,
    (v N.V-e110 , e N.E-a1102) ,
    (v N.V-v01 , e N.E-a1100) ,
    (v N.V-e111 , e N.E-a1110) ,
    (v N.V-e200 , e N.E-a2000) ,
    (v N.V-e201 , e N.E-a2010) ,
    (v N.V-e210 , e N.E-a2100) ,
    (v N.V-e211 , e N.E-a2110) ,
    (v N.V-f000 , e N.E-b0000) ,
    (v N.V-f100 , e N.E-b1000) ,
    (v N.V-f010 , e N.E-b0100) ,
    (v N.V-f110 , e N.E-b1100) ,
    (v N.V-f001 , e N.E-b0010) ,
    (v N.V-f101 , e N.E-b1010) ,
    (v N.V-f011 , e N.E-b0110) ,
    (v N.V-f111 , e N.E-b1110) ,
    (e N.E-c0102 , invEq (triangle-square-equiv (e N.E-a0102) (e N.E-b0100) (e N.E-c0102)) (h D-t01002)) ,
    (e N.E-b0101 , invEq (triangle-square-equiv (e N.E-a1002) (e N.E-b0101) (e N.E-c0102)) (h D-t01012)) ,
    (e N.E-c0100 , invEq (triangle-square-equiv (e N.E-a1000) (e N.E-b0101) (e N.E-c0100)) (h D-t01010)) ,
    (e N.E-b0102 , invEq (triangle-square-equiv (e N.E-a2010) (e N.E-b0102) (e N.E-c0100)) (h D-t01020)) ,
    (e N.E-c0101 , invEq (triangle-square-equiv (e N.E-a0101) (e N.E-b0100) (e N.E-c0101)) (h D-t01001)) ,
    (e N.E-a2011 , invEq (triangle-square-equiv (e N.E-a2011) (e N.E-b0102) (e N.E-c0101)) (h D-t01021)) ,
    (e N.E-c0111 , invEq (triangle-square-equiv (e N.E-a0111) (e N.E-b0110) (e N.E-c0111)) (h D-t01101)) ,
    (e N.E-b0112 , invEq (triangle-square-equiv (e N.E-a2011) (e N.E-b0112) (e N.E-c0111)) (h D-t01121)) ,
    (e N.E-c0110 , invEq (triangle-square-equiv (e N.E-a2010) (e N.E-b0112) (e N.E-c0110)) (h D-t01120)) ,
    (e N.E-b0111 , invEq (triangle-square-equiv (e N.E-a1010) (e N.E-b0111) (e N.E-c0110)) (h D-t01110)) ,
    (e N.E-c1002 , invEq (triangle-square-equiv (e N.E-a0002) (e N.E-b1000) (e N.E-c1002)) (h D-t10002)) ,
    (e N.E-b1001 , invEq (triangle-square-equiv (e N.E-a1102) (e N.E-b1001) (e N.E-c1002)) (h D-t10012)) ,
    (e N.E-c1000 , invEq (triangle-square-equiv (e N.E-a1100) (e N.E-b1001) (e N.E-c1000)) (h D-t10010)) ,
    (e N.E-b1002 , invEq (triangle-square-equiv (e N.E-a2100) (e N.E-b1002) (e N.E-c1000)) (h D-t10020)) ,
    (e N.E-c1001 , invEq (triangle-square-equiv (e N.E-a0001) (e N.E-b1000) (e N.E-c1001)) (h D-t10001)) ,
    (e N.E-a2101 , invEq (triangle-square-equiv (e N.E-a2101) (e N.E-b1002) (e N.E-c1001)) (h D-t10021)) ,
    (e N.E-c1011 , invEq (triangle-square-equiv (e N.E-a0011) (e N.E-b1010) (e N.E-c1011)) (h D-t10101)) ,
    (e N.E-b1012 , invEq (triangle-square-equiv (e N.E-a2101) (e N.E-b1012) (e N.E-c1011)) (h D-t10121)) ,
    (e N.E-c1010 , invEq (triangle-square-equiv (e N.E-a2100) (e N.E-b1012) (e N.E-c1010)) (h D-t10120)) ,
    (e N.E-b1011 , invEq (triangle-square-equiv (e N.E-a1110) (e N.E-b1011) (e N.E-c1010)) (h D-t10110)) ,
    (e N.E-c1012 , invEq (triangle-square-equiv (e N.E-a0012) (e N.E-b1010) (e N.E-c1012)) (h D-t10102)) ,
    (e N.E-a1112 , invEq (triangle-square-equiv (e N.E-a1112) (e N.E-b1011) (e N.E-c1012)) (h D-t10112)) ,
    (e N.E-c1102 , invEq (triangle-square-equiv (e N.E-a0102) (e N.E-b1100) (e N.E-c1102)) (h D-t11002)) ,
    (e N.E-b1101 , invEq (triangle-square-equiv (e N.E-a1102) (e N.E-b1101) (e N.E-c1102)) (h D-t11012)) ,
    (e N.E-c1100 , invEq (triangle-square-equiv (e N.E-a1100) (e N.E-b1101) (e N.E-c1100)) (h D-t11010)) ,
    (e N.E-b1102 , invEq (triangle-square-equiv (e N.E-a2110) (e N.E-b1102) (e N.E-c1100)) (h D-t11020)) ,
    (e N.E-c1101 , invEq (triangle-square-equiv (e N.E-a0101) (e N.E-b1100) (e N.E-c1101)) (h D-t11001)) ,
    (e N.E-a2111 , invEq (triangle-square-equiv (e N.E-a2111) (e N.E-b1102) (e N.E-c1101)) (h D-t11021)) ,
    (e N.E-c1111 , invEq (triangle-square-equiv (e N.E-a0111) (e N.E-b1110) (e N.E-c1111)) (h D-t11101)) ,
    (e N.E-b1112 , invEq (triangle-square-equiv (e N.E-a2111) (e N.E-b1112) (e N.E-c1111)) (h D-t11121)) ,
    (e N.E-c1110 , invEq (triangle-square-equiv (e N.E-a2110) (e N.E-b1112) (e N.E-c1110)) (h D-t11120)) ,
    (e N.E-b1111 , invEq (triangle-square-equiv (e N.E-a1110) (e N.E-b1111) (e N.E-c1110)) (h D-t11110)) ,
    (e N.E-c1112 , invEq (triangle-square-equiv (e N.E-a1112) (e N.E-b1111) (e N.E-c1112)) (h D-t11112)) ,
    (e N.E-a0112 , invEq (triangle-square-equiv (e N.E-a0112) (e N.E-b1110) (e N.E-c1112)) (h D-t11102)) ,
    (e N.E-c0112 , invEq (triangle-square-equiv (e N.E-a0112) (e N.E-b0110) (e N.E-c0112)) (h D-t01102)) ,
    (e N.E-a1012 , invEq (triangle-square-equiv (e N.E-a1012) (e N.E-b0111) (e N.E-c0112)) (h D-t01112)) ,
    (e N.E-c0012 , invEq (triangle-square-equiv (e N.E-a0012) (e N.E-b0010) (e N.E-c0012)) (h D-t00102)) ,
    (e N.E-b0011 , invEq (triangle-square-equiv (e N.E-a1012) (e N.E-b0011) (e N.E-c0012)) (h D-t00112)) ,
    (e N.E-c0010 , invEq (triangle-square-equiv (e N.E-a1010) (e N.E-b0011) (e N.E-c0010)) (h D-t00110)) ,
    (e N.E-b0012 , invEq (triangle-square-equiv (e N.E-a2000) (e N.E-b0012) (e N.E-c0010)) (h D-t00120)) ,
    (e N.E-c0011 , invEq (triangle-square-equiv (e N.E-a0011) (e N.E-b0010) (e N.E-c0011)) (h D-t00101)) ,
    (e N.E-a2001 , invEq (triangle-square-equiv (e N.E-a2001) (e N.E-b0012) (e N.E-c0011)) (h D-t00121)) ,
    (e N.E-c0002 , invEq (triangle-square-equiv (e N.E-a0002) (e N.E-b0000) (e N.E-c0002)) (h D-t00002)) ,
    (e N.E-b0001 , invEq (triangle-square-equiv (e N.E-a1002) (e N.E-b0001) (e N.E-c0002)) (h D-t00012)) ,
    (e N.E-c0000 , invEq (triangle-square-equiv (e N.E-a1000) (e N.E-b0001) (e N.E-c0000)) (h D-t00010)) ,
    (e N.E-b0002 , invEq (triangle-square-equiv (e N.E-a2000) (e N.E-b0002) (e N.E-c0000)) (h D-t00020)) ,
    (e N.E-c0001 , invEq (triangle-square-equiv (e N.E-a2001) (e N.E-b0002) (e N.E-c0001)) (h D-t00021)) ,
    tt

  decode : DiskCode Y → M.Cells
  decode d = (vertices d , edges d) , chambers d

  vertices-eta : (w : M.Cells) → vertices (encode w) ≡ fst (fst w)
  vertices-eta ((v , e) , h) i N.V-v00 = v N.V-v00
  vertices-eta ((v , e) , h) i N.V-v01 = v N.V-v01
  vertices-eta ((v , e) , h) i N.V-v10 = v N.V-v10
  vertices-eta ((v , e) , h) i N.V-v11 = v N.V-v11
  vertices-eta ((v , e) , h) i N.V-v20 = v N.V-v20
  vertices-eta ((v , e) , h) i N.V-v21 = v N.V-v21
  vertices-eta ((v , e) , h) i N.V-e000 = v N.V-e000
  vertices-eta ((v , e) , h) i N.V-e001 = v N.V-e001
  vertices-eta ((v , e) , h) i N.V-e010 = v N.V-e010
  vertices-eta ((v , e) , h) i N.V-e011 = v N.V-e011
  vertices-eta ((v , e) , h) i N.V-e100 = v N.V-e100
  vertices-eta ((v , e) , h) i N.V-e101 = v N.V-e101
  vertices-eta ((v , e) , h) i N.V-e110 = v N.V-e110
  vertices-eta ((v , e) , h) i N.V-e111 = v N.V-e111
  vertices-eta ((v , e) , h) i N.V-e200 = v N.V-e200
  vertices-eta ((v , e) , h) i N.V-e201 = v N.V-e201
  vertices-eta ((v , e) , h) i N.V-e210 = v N.V-e210
  vertices-eta ((v , e) , h) i N.V-e211 = v N.V-e211
  vertices-eta ((v , e) , h) i N.V-f000 = v N.V-f000
  vertices-eta ((v , e) , h) i N.V-f100 = v N.V-f100
  vertices-eta ((v , e) , h) i N.V-f010 = v N.V-f010
  vertices-eta ((v , e) , h) i N.V-f110 = v N.V-f110
  vertices-eta ((v , e) , h) i N.V-f001 = v N.V-f001
  vertices-eta ((v , e) , h) i N.V-f101 = v N.V-f101
  vertices-eta ((v , e) , h) i N.V-f011 = v N.V-f011
  vertices-eta ((v , e) , h) i N.V-f111 = v N.V-f111

  edges-eta : (w : M.Cells) → PathP (λ i → (e : N.Edge) → vertices-eta w i (N.source e) ≡ vertices-eta w i (N.target e)) (edges (encode w)) (snd (fst w))
  edges-eta ((v , e) , h) i N.E-a0001 = e N.E-a0001
  edges-eta ((v , e) , h) i N.E-a0002 = e N.E-a0002
  edges-eta ((v , e) , h) i N.E-a0011 = e N.E-a0011
  edges-eta ((v , e) , h) i N.E-a0012 = e N.E-a0012
  edges-eta ((v , e) , h) i N.E-a0101 = e N.E-a0101
  edges-eta ((v , e) , h) i N.E-a0102 = e N.E-a0102
  edges-eta ((v , e) , h) i N.E-a0111 = e N.E-a0111
  edges-eta ((v , e) , h) i N.E-a0112 = e N.E-a0112
  edges-eta ((v , e) , h) i N.E-a1000 = e N.E-a1000
  edges-eta ((v , e) , h) i N.E-a1002 = e N.E-a1002
  edges-eta ((v , e) , h) i N.E-a1010 = e N.E-a1010
  edges-eta ((v , e) , h) i N.E-a1012 = e N.E-a1012
  edges-eta ((v , e) , h) i N.E-a1100 = e N.E-a1100
  edges-eta ((v , e) , h) i N.E-a1102 = e N.E-a1102
  edges-eta ((v , e) , h) i N.E-a1110 = e N.E-a1110
  edges-eta ((v , e) , h) i N.E-a1112 = e N.E-a1112
  edges-eta ((v , e) , h) i N.E-a2000 = e N.E-a2000
  edges-eta ((v , e) , h) i N.E-a2001 = e N.E-a2001
  edges-eta ((v , e) , h) i N.E-a2010 = e N.E-a2010
  edges-eta ((v , e) , h) i N.E-a2011 = e N.E-a2011
  edges-eta ((v , e) , h) i N.E-a2100 = e N.E-a2100
  edges-eta ((v , e) , h) i N.E-a2101 = e N.E-a2101
  edges-eta ((v , e) , h) i N.E-a2110 = e N.E-a2110
  edges-eta ((v , e) , h) i N.E-a2111 = e N.E-a2111
  edges-eta ((v , e) , h) i N.E-b0000 = e N.E-b0000
  edges-eta ((v , e) , h) i N.E-c0000 = e N.E-c0000
  edges-eta ((v , e) , h) i N.E-b0001 = e N.E-b0001
  edges-eta ((v , e) , h) i N.E-c0001 = e N.E-c0001
  edges-eta ((v , e) , h) i N.E-b0002 = e N.E-b0002
  edges-eta ((v , e) , h) i N.E-c0002 = e N.E-c0002
  edges-eta ((v , e) , h) i N.E-b1000 = e N.E-b1000
  edges-eta ((v , e) , h) i N.E-c1000 = e N.E-c1000
  edges-eta ((v , e) , h) i N.E-b1001 = e N.E-b1001
  edges-eta ((v , e) , h) i N.E-c1001 = e N.E-c1001
  edges-eta ((v , e) , h) i N.E-b1002 = e N.E-b1002
  edges-eta ((v , e) , h) i N.E-c1002 = e N.E-c1002
  edges-eta ((v , e) , h) i N.E-b0100 = e N.E-b0100
  edges-eta ((v , e) , h) i N.E-c0100 = e N.E-c0100
  edges-eta ((v , e) , h) i N.E-b0101 = e N.E-b0101
  edges-eta ((v , e) , h) i N.E-c0101 = e N.E-c0101
  edges-eta ((v , e) , h) i N.E-b0102 = e N.E-b0102
  edges-eta ((v , e) , h) i N.E-c0102 = e N.E-c0102
  edges-eta ((v , e) , h) i N.E-b1100 = e N.E-b1100
  edges-eta ((v , e) , h) i N.E-c1100 = e N.E-c1100
  edges-eta ((v , e) , h) i N.E-b1101 = e N.E-b1101
  edges-eta ((v , e) , h) i N.E-c1101 = e N.E-c1101
  edges-eta ((v , e) , h) i N.E-b1102 = e N.E-b1102
  edges-eta ((v , e) , h) i N.E-c1102 = e N.E-c1102
  edges-eta ((v , e) , h) i N.E-b0010 = e N.E-b0010
  edges-eta ((v , e) , h) i N.E-c0010 = e N.E-c0010
  edges-eta ((v , e) , h) i N.E-b0011 = e N.E-b0011
  edges-eta ((v , e) , h) i N.E-c0011 = e N.E-c0011
  edges-eta ((v , e) , h) i N.E-b0012 = e N.E-b0012
  edges-eta ((v , e) , h) i N.E-c0012 = e N.E-c0012
  edges-eta ((v , e) , h) i N.E-b1010 = e N.E-b1010
  edges-eta ((v , e) , h) i N.E-c1010 = e N.E-c1010
  edges-eta ((v , e) , h) i N.E-b1011 = e N.E-b1011
  edges-eta ((v , e) , h) i N.E-c1011 = e N.E-c1011
  edges-eta ((v , e) , h) i N.E-b1012 = e N.E-b1012
  edges-eta ((v , e) , h) i N.E-c1012 = e N.E-c1012
  edges-eta ((v , e) , h) i N.E-b0110 = e N.E-b0110
  edges-eta ((v , e) , h) i N.E-c0110 = e N.E-c0110
  edges-eta ((v , e) , h) i N.E-b0111 = e N.E-b0111
  edges-eta ((v , e) , h) i N.E-c0111 = e N.E-c0111
  edges-eta ((v , e) , h) i N.E-b0112 = e N.E-b0112
  edges-eta ((v , e) , h) i N.E-c0112 = e N.E-c0112
  edges-eta ((v , e) , h) i N.E-b1110 = e N.E-b1110
  edges-eta ((v , e) , h) i N.E-c1110 = e N.E-c1110
  edges-eta ((v , e) , h) i N.E-b1111 = e N.E-b1111
  edges-eta ((v , e) , h) i N.E-c1111 = e N.E-c1111
  edges-eta ((v , e) , h) i N.E-b1112 = e N.E-b1112
  edges-eta ((v , e) , h) i N.E-c1112 = e N.E-c1112

  chambers-eta : (w : M.Cells) → PathP (λ i → (t : DiskTriangle) → M.M.Word (vertices-eta w i , edges-eta w i) (disk-label t) ≡ refl) (chambers (encode w)) (snd w)
  chambers-eta ((v , e) , h) i D-t00002 = secEq (triangle-square-equiv (e N.E-a0002) (e N.E-b0000) (e N.E-c0002)) (h D-t00002) i
  chambers-eta ((v , e) , h) i D-t00010 = secEq (triangle-square-equiv (e N.E-a1000) (e N.E-b0001) (e N.E-c0000)) (h D-t00010) i
  chambers-eta ((v , e) , h) i D-t00012 = secEq (triangle-square-equiv (e N.E-a1002) (e N.E-b0001) (e N.E-c0002)) (h D-t00012) i
  chambers-eta ((v , e) , h) i D-t00020 = secEq (triangle-square-equiv (e N.E-a2000) (e N.E-b0002) (e N.E-c0000)) (h D-t00020) i
  chambers-eta ((v , e) , h) i D-t00021 = secEq (triangle-square-equiv (e N.E-a2001) (e N.E-b0002) (e N.E-c0001)) (h D-t00021) i
  chambers-eta ((v , e) , h) i D-t10001 = secEq (triangle-square-equiv (e N.E-a0001) (e N.E-b1000) (e N.E-c1001)) (h D-t10001) i
  chambers-eta ((v , e) , h) i D-t10002 = secEq (triangle-square-equiv (e N.E-a0002) (e N.E-b1000) (e N.E-c1002)) (h D-t10002) i
  chambers-eta ((v , e) , h) i D-t10010 = secEq (triangle-square-equiv (e N.E-a1100) (e N.E-b1001) (e N.E-c1000)) (h D-t10010) i
  chambers-eta ((v , e) , h) i D-t10012 = secEq (triangle-square-equiv (e N.E-a1102) (e N.E-b1001) (e N.E-c1002)) (h D-t10012) i
  chambers-eta ((v , e) , h) i D-t10020 = secEq (triangle-square-equiv (e N.E-a2100) (e N.E-b1002) (e N.E-c1000)) (h D-t10020) i
  chambers-eta ((v , e) , h) i D-t10021 = secEq (triangle-square-equiv (e N.E-a2101) (e N.E-b1002) (e N.E-c1001)) (h D-t10021) i
  chambers-eta ((v , e) , h) i D-t01001 = secEq (triangle-square-equiv (e N.E-a0101) (e N.E-b0100) (e N.E-c0101)) (h D-t01001) i
  chambers-eta ((v , e) , h) i D-t01002 = secEq (triangle-square-equiv (e N.E-a0102) (e N.E-b0100) (e N.E-c0102)) (h D-t01002) i
  chambers-eta ((v , e) , h) i D-t01010 = secEq (triangle-square-equiv (e N.E-a1000) (e N.E-b0101) (e N.E-c0100)) (h D-t01010) i
  chambers-eta ((v , e) , h) i D-t01012 = secEq (triangle-square-equiv (e N.E-a1002) (e N.E-b0101) (e N.E-c0102)) (h D-t01012) i
  chambers-eta ((v , e) , h) i D-t01020 = secEq (triangle-square-equiv (e N.E-a2010) (e N.E-b0102) (e N.E-c0100)) (h D-t01020) i
  chambers-eta ((v , e) , h) i D-t01021 = secEq (triangle-square-equiv (e N.E-a2011) (e N.E-b0102) (e N.E-c0101)) (h D-t01021) i
  chambers-eta ((v , e) , h) i D-t11001 = secEq (triangle-square-equiv (e N.E-a0101) (e N.E-b1100) (e N.E-c1101)) (h D-t11001) i
  chambers-eta ((v , e) , h) i D-t11002 = secEq (triangle-square-equiv (e N.E-a0102) (e N.E-b1100) (e N.E-c1102)) (h D-t11002) i
  chambers-eta ((v , e) , h) i D-t11010 = secEq (triangle-square-equiv (e N.E-a1100) (e N.E-b1101) (e N.E-c1100)) (h D-t11010) i
  chambers-eta ((v , e) , h) i D-t11012 = secEq (triangle-square-equiv (e N.E-a1102) (e N.E-b1101) (e N.E-c1102)) (h D-t11012) i
  chambers-eta ((v , e) , h) i D-t11020 = secEq (triangle-square-equiv (e N.E-a2110) (e N.E-b1102) (e N.E-c1100)) (h D-t11020) i
  chambers-eta ((v , e) , h) i D-t11021 = secEq (triangle-square-equiv (e N.E-a2111) (e N.E-b1102) (e N.E-c1101)) (h D-t11021) i
  chambers-eta ((v , e) , h) i D-t00101 = secEq (triangle-square-equiv (e N.E-a0011) (e N.E-b0010) (e N.E-c0011)) (h D-t00101) i
  chambers-eta ((v , e) , h) i D-t00102 = secEq (triangle-square-equiv (e N.E-a0012) (e N.E-b0010) (e N.E-c0012)) (h D-t00102) i
  chambers-eta ((v , e) , h) i D-t00110 = secEq (triangle-square-equiv (e N.E-a1010) (e N.E-b0011) (e N.E-c0010)) (h D-t00110) i
  chambers-eta ((v , e) , h) i D-t00112 = secEq (triangle-square-equiv (e N.E-a1012) (e N.E-b0011) (e N.E-c0012)) (h D-t00112) i
  chambers-eta ((v , e) , h) i D-t00120 = secEq (triangle-square-equiv (e N.E-a2000) (e N.E-b0012) (e N.E-c0010)) (h D-t00120) i
  chambers-eta ((v , e) , h) i D-t00121 = secEq (triangle-square-equiv (e N.E-a2001) (e N.E-b0012) (e N.E-c0011)) (h D-t00121) i
  chambers-eta ((v , e) , h) i D-t10101 = secEq (triangle-square-equiv (e N.E-a0011) (e N.E-b1010) (e N.E-c1011)) (h D-t10101) i
  chambers-eta ((v , e) , h) i D-t10102 = secEq (triangle-square-equiv (e N.E-a0012) (e N.E-b1010) (e N.E-c1012)) (h D-t10102) i
  chambers-eta ((v , e) , h) i D-t10110 = secEq (triangle-square-equiv (e N.E-a1110) (e N.E-b1011) (e N.E-c1010)) (h D-t10110) i
  chambers-eta ((v , e) , h) i D-t10112 = secEq (triangle-square-equiv (e N.E-a1112) (e N.E-b1011) (e N.E-c1012)) (h D-t10112) i
  chambers-eta ((v , e) , h) i D-t10120 = secEq (triangle-square-equiv (e N.E-a2100) (e N.E-b1012) (e N.E-c1010)) (h D-t10120) i
  chambers-eta ((v , e) , h) i D-t10121 = secEq (triangle-square-equiv (e N.E-a2101) (e N.E-b1012) (e N.E-c1011)) (h D-t10121) i
  chambers-eta ((v , e) , h) i D-t01101 = secEq (triangle-square-equiv (e N.E-a0111) (e N.E-b0110) (e N.E-c0111)) (h D-t01101) i
  chambers-eta ((v , e) , h) i D-t01102 = secEq (triangle-square-equiv (e N.E-a0112) (e N.E-b0110) (e N.E-c0112)) (h D-t01102) i
  chambers-eta ((v , e) , h) i D-t01110 = secEq (triangle-square-equiv (e N.E-a1010) (e N.E-b0111) (e N.E-c0110)) (h D-t01110) i
  chambers-eta ((v , e) , h) i D-t01112 = secEq (triangle-square-equiv (e N.E-a1012) (e N.E-b0111) (e N.E-c0112)) (h D-t01112) i
  chambers-eta ((v , e) , h) i D-t01120 = secEq (triangle-square-equiv (e N.E-a2010) (e N.E-b0112) (e N.E-c0110)) (h D-t01120) i
  chambers-eta ((v , e) , h) i D-t01121 = secEq (triangle-square-equiv (e N.E-a2011) (e N.E-b0112) (e N.E-c0111)) (h D-t01121) i
  chambers-eta ((v , e) , h) i D-t11101 = secEq (triangle-square-equiv (e N.E-a0111) (e N.E-b1110) (e N.E-c1111)) (h D-t11101) i
  chambers-eta ((v , e) , h) i D-t11102 = secEq (triangle-square-equiv (e N.E-a0112) (e N.E-b1110) (e N.E-c1112)) (h D-t11102) i
  chambers-eta ((v , e) , h) i D-t11110 = secEq (triangle-square-equiv (e N.E-a1110) (e N.E-b1111) (e N.E-c1110)) (h D-t11110) i
  chambers-eta ((v , e) , h) i D-t11112 = secEq (triangle-square-equiv (e N.E-a1112) (e N.E-b1111) (e N.E-c1112)) (h D-t11112) i
  chambers-eta ((v , e) , h) i D-t11120 = secEq (triangle-square-equiv (e N.E-a2110) (e N.E-b1112) (e N.E-c1110)) (h D-t11120) i
  chambers-eta ((v , e) , h) i D-t11121 = secEq (triangle-square-equiv (e N.E-a2111) (e N.E-b1112) (e N.E-c1111)) (h D-t11121) i

  code-Iso : Iso M.Cells (DiskCode Y)
  code-Iso .Iso.fun = encode
  code-Iso .Iso.inv = decode
  code-Iso .Iso.sec (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe110 , pa1102) , (xv01 , pa1100) , (xe111 , pa1110) , (xe200 , pa2000) , (xe201 , pa2010) , (xe210 , pa2100) , (xe211 , pa2110) , (xf000 , pb0000) , (xf100 , pb1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pc0101 , qt01001) , (pa2011 , qt01021) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc1002 , qt10002) , (pb1001 , qt10012) , (pc1000 , qt10010) , (pb1002 , qt10020) , (pc1001 , qt10001) , (pa2101 , qt10021) , (pc1011 , qt10101) , (pb1012 , qt10121) , (pc1010 , qt10120) , (pb1011 , qt10110) , (pc1012 , qt10102) , (pa1112 , qt10112) , (pc1102 , qt11002) , (pb1101 , qt11012) , (pc1100 , qt11010) , (pb1102 , qt11020) , (pc1101 , qt11001) , (pa2111 , qt11021) , (pc1111 , qt11101) , (pb1112 , qt11121) , (pc1110 , qt11120) , (pb1111 , qt11110) , (pc1112 , qt11112) , (pa0112 , qt11102) , (pc0112 , qt01102) , (pa1012 , qt01112) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc0010 , qt00110) , (pb0012 , qt00120) , (pc0011 , qt00101) , (pa2001 , qt00121) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pc0001 , qt00021) , tt) i =
    xv00 ,
    (xe100 , pa1000) ,
    (xv20 , pa1002) ,
    (xe000 , pa0002) ,
    (xv10 , pa0001) ,
    (xe001 , pa0011) ,
    (xv21 , pa0012) ,
    (xe010 , pa0102) ,
    (xv11 , pa0101) ,
    (xe011 , pa0111) ,
    (xe101 , pa1010) ,
    (xe110 , pa1102) ,
    (xv01 , pa1100) ,
    (xe111 , pa1110) ,
    (xe200 , pa2000) ,
    (xe201 , pa2010) ,
    (xe210 , pa2100) ,
    (xe211 , pa2110) ,
    (xf000 , pb0000) ,
    (xf100 , pb1000) ,
    (xf010 , pb0100) ,
    (xf110 , pb1100) ,
    (xf001 , pb0010) ,
    (xf101 , pb1010) ,
    (xf011 , pb0110) ,
    (xf111 , pb1110) ,
    (pc0102 , retEq (triangle-square-equiv pa0102 pb0100 pc0102) qt01002 i) ,
    (pb0101 , retEq (triangle-square-equiv pa1002 pb0101 pc0102) qt01012 i) ,
    (pc0100 , retEq (triangle-square-equiv pa1000 pb0101 pc0100) qt01010 i) ,
    (pb0102 , retEq (triangle-square-equiv pa2010 pb0102 pc0100) qt01020 i) ,
    (pc0101 , retEq (triangle-square-equiv pa0101 pb0100 pc0101) qt01001 i) ,
    (pa2011 , retEq (triangle-square-equiv pa2011 pb0102 pc0101) qt01021 i) ,
    (pc0111 , retEq (triangle-square-equiv pa0111 pb0110 pc0111) qt01101 i) ,
    (pb0112 , retEq (triangle-square-equiv pa2011 pb0112 pc0111) qt01121 i) ,
    (pc0110 , retEq (triangle-square-equiv pa2010 pb0112 pc0110) qt01120 i) ,
    (pb0111 , retEq (triangle-square-equiv pa1010 pb0111 pc0110) qt01110 i) ,
    (pc1002 , retEq (triangle-square-equiv pa0002 pb1000 pc1002) qt10002 i) ,
    (pb1001 , retEq (triangle-square-equiv pa1102 pb1001 pc1002) qt10012 i) ,
    (pc1000 , retEq (triangle-square-equiv pa1100 pb1001 pc1000) qt10010 i) ,
    (pb1002 , retEq (triangle-square-equiv pa2100 pb1002 pc1000) qt10020 i) ,
    (pc1001 , retEq (triangle-square-equiv pa0001 pb1000 pc1001) qt10001 i) ,
    (pa2101 , retEq (triangle-square-equiv pa2101 pb1002 pc1001) qt10021 i) ,
    (pc1011 , retEq (triangle-square-equiv pa0011 pb1010 pc1011) qt10101 i) ,
    (pb1012 , retEq (triangle-square-equiv pa2101 pb1012 pc1011) qt10121 i) ,
    (pc1010 , retEq (triangle-square-equiv pa2100 pb1012 pc1010) qt10120 i) ,
    (pb1011 , retEq (triangle-square-equiv pa1110 pb1011 pc1010) qt10110 i) ,
    (pc1012 , retEq (triangle-square-equiv pa0012 pb1010 pc1012) qt10102 i) ,
    (pa1112 , retEq (triangle-square-equiv pa1112 pb1011 pc1012) qt10112 i) ,
    (pc1102 , retEq (triangle-square-equiv pa0102 pb1100 pc1102) qt11002 i) ,
    (pb1101 , retEq (triangle-square-equiv pa1102 pb1101 pc1102) qt11012 i) ,
    (pc1100 , retEq (triangle-square-equiv pa1100 pb1101 pc1100) qt11010 i) ,
    (pb1102 , retEq (triangle-square-equiv pa2110 pb1102 pc1100) qt11020 i) ,
    (pc1101 , retEq (triangle-square-equiv pa0101 pb1100 pc1101) qt11001 i) ,
    (pa2111 , retEq (triangle-square-equiv pa2111 pb1102 pc1101) qt11021 i) ,
    (pc1111 , retEq (triangle-square-equiv pa0111 pb1110 pc1111) qt11101 i) ,
    (pb1112 , retEq (triangle-square-equiv pa2111 pb1112 pc1111) qt11121 i) ,
    (pc1110 , retEq (triangle-square-equiv pa2110 pb1112 pc1110) qt11120 i) ,
    (pb1111 , retEq (triangle-square-equiv pa1110 pb1111 pc1110) qt11110 i) ,
    (pc1112 , retEq (triangle-square-equiv pa1112 pb1111 pc1112) qt11112 i) ,
    (pa0112 , retEq (triangle-square-equiv pa0112 pb1110 pc1112) qt11102 i) ,
    (pc0112 , retEq (triangle-square-equiv pa0112 pb0110 pc0112) qt01102 i) ,
    (pa1012 , retEq (triangle-square-equiv pa1012 pb0111 pc0112) qt01112 i) ,
    (pc0012 , retEq (triangle-square-equiv pa0012 pb0010 pc0012) qt00102 i) ,
    (pb0011 , retEq (triangle-square-equiv pa1012 pb0011 pc0012) qt00112 i) ,
    (pc0010 , retEq (triangle-square-equiv pa1010 pb0011 pc0010) qt00110 i) ,
    (pb0012 , retEq (triangle-square-equiv pa2000 pb0012 pc0010) qt00120 i) ,
    (pc0011 , retEq (triangle-square-equiv pa0011 pb0010 pc0011) qt00101 i) ,
    (pa2001 , retEq (triangle-square-equiv pa2001 pb0012 pc0011) qt00121 i) ,
    (pc0002 , retEq (triangle-square-equiv pa0002 pb0000 pc0002) qt00002 i) ,
    (pb0001 , retEq (triangle-square-equiv pa1002 pb0001 pc0002) qt00012 i) ,
    (pc0000 , retEq (triangle-square-equiv pa1000 pb0001 pc0000) qt00010 i) ,
    (pb0002 , retEq (triangle-square-equiv pa2000 pb0002 pc0000) qt00020 i) ,
    (pc0001 , retEq (triangle-square-equiv pa2001 pb0002 pc0001) qt00021 i) ,
    tt
  code-Iso .Iso.ret w i = (vertices-eta w i , edges-eta w i) , chambers-eta w i

  abstract
    maps-code-equiv : (NumericDisk → Y) ≃ DiskCode Y
    maps-code-equiv = compEquiv M.cells-equiv (isoToEquiv code-Iso)

    maps-code-vertex : (h : NumericDisk → Y) → fst (fst maps-code-equiv h) ≡ h disk-root
    maps-code-vertex h = refl
