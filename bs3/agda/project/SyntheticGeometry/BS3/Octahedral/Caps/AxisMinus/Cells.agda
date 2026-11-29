{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Caps.AxisMinus.Cells where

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
import SyntheticGeometry.BS3.Octahedral.Caps.AxisMinus.Presentation as Q

private
  variable ℓ : Level

Code : (Y : Type ℓ) → Type ℓ
Code Y =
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
  Σ[ za2000 ∈ (Σ[ x ∈ Y ] xv00 ≡ x) ]
  let xe200 = fst za2000; pa2000 = snd za2000 in
  Σ[ za2010 ∈ (Σ[ x ∈ Y ] xv00 ≡ x) ]
  let xe201 = fst za2010; pa2010 = snd za2010 in
  Σ[ zb0000 ∈ (Σ[ x ∈ Y ] xe000 ≡ x) ]
  let xf000 = fst zb0000; pb0000 = snd zb0000 in
  Σ[ zb0100 ∈ (Σ[ x ∈ Y ] xe010 ≡ x) ]
  let xf010 = fst zb0100; pb0100 = snd zb0100 in
  Σ[ zb0010 ∈ (Σ[ x ∈ Y ] xe001 ≡ x) ]
  let xf001 = fst zb0010; pb0010 = snd zb0010 in
  Σ[ zb0110 ∈ (Σ[ x ∈ Y ] xe011 ≡ x) ]
  let xf011 = fst zb0110; pb0110 = snd zb0110 in
  Σ[ zc0001 ∈ LongPair pa0001 pb0000 ]
  let pc0001 = fst zc0001; qt00001 = snd zc0001 in
  Σ[ zc0002 ∈ LongPair pa0002 pb0000 ]
  let pc0002 = fst zc0002; qt00002 = snd zc0002 in
  Σ[ zb0001 ∈ LastPair pa1002 pc0002 ]
  let pb0001 = fst zb0001; qt00012 = snd zb0001 in
  Σ[ zc0000 ∈ LongPair pa1000 pb0001 ]
  let pc0000 = fst zc0000; qt00010 = snd zc0000 in
  Σ[ zb0002 ∈ LastPair pa2000 pc0000 ]
  let pb0002 = fst zb0002; qt00020 = snd zb0002 in
  Σ[ za2001 ∈ FirstPair pb0002 pc0001 ]
  let pa2001 = fst za2001; qt00021 = snd za2001 in
  Σ[ zc0101 ∈ LongPair pa0101 pb0100 ]
  let pc0101 = fst zc0101; qt01001 = snd zc0101 in
  Σ[ zc0102 ∈ LongPair pa0102 pb0100 ]
  let pc0102 = fst zc0102; qt01002 = snd zc0102 in
  Σ[ zb0101 ∈ LastPair pa1002 pc0102 ]
  let pb0101 = fst zb0101; qt01012 = snd zb0101 in
  Σ[ zc0100 ∈ LongPair pa1000 pb0101 ]
  let pc0100 = fst zc0100; qt01010 = snd zc0100 in
  Σ[ zb0102 ∈ LastPair pa2010 pc0100 ]
  let pb0102 = fst zb0102; qt01020 = snd zb0102 in
  Σ[ za2011 ∈ FirstPair pb0102 pc0101 ]
  let pa2011 = fst za2011; qt01021 = snd za2011 in
  Σ[ zc0011 ∈ LongPair pa0011 pb0010 ]
  let pc0011 = fst zc0011; qt00101 = snd zc0011 in
  Σ[ zc0012 ∈ LongPair pa0012 pb0010 ]
  let pc0012 = fst zc0012; qt00102 = snd zc0012 in
  Σ[ zb0012 ∈ LastPair pa2001 pc0011 ]
  let pb0012 = fst zb0012; qt00121 = snd zb0012 in
  Σ[ zc0010 ∈ LongPair pa2000 pb0012 ]
  let pc0010 = fst zc0010; qt00120 = snd zc0010 in
  Σ[ zb0011 ∈ LastPair pa1010 pc0010 ]
  let pb0011 = fst zb0011; qt00110 = snd zb0011 in
  Σ[ za1012 ∈ FirstPair pb0011 pc0012 ]
  let pa1012 = fst za1012; qt00112 = snd za1012 in
  Σ[ zc0111 ∈ LongPair pa0111 pb0110 ]
  let pc0111 = fst zc0111; qt01101 = snd zc0111 in
  Σ[ zb0112 ∈ LastPair pa2011 pc0111 ]
  let pb0112 = fst zb0112; qt01121 = snd zb0112 in
  Σ[ zc0110 ∈ LongPair pa2010 pb0112 ]
  let pc0110 = fst zc0110; qt01120 = snd zc0110 in
  Σ[ zb0111 ∈ LastPair pa1010 pc0110 ]
  let pb0111 = fst zb0111; qt01110 = snd zb0111 in
  Σ[ zc0112 ∈ LongPair pa1012 pb0111 ]
  let pc0112 = fst zc0112; qt01112 = snd zc0112 in
  Σ[ za0112 ∈ FirstPair pb0110 pc0112 ]
  let pa0112 = fst za0112; qt01102 = snd za0112 in
  Unit

module Maps {ℓ : Level} (Y : Type ℓ) where
  module M = MappingOut Q.presentation Y

  vertices : Code Y → Q.Vertex → Y
  vertices (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe200 , pa2000) , (xe201 , pa2010) , (xf000 , pb0000) , (xf010 , pb0100) , (xf001 , pb0010) , (xf011 , pb0110) , (pc0001 , qt00001) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pa2001 , qt00021) , (pc0101 , qt01001) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pa2011 , qt01021) , (pc0011 , qt00101) , (pc0012 , qt00102) , (pb0012 , qt00121) , (pc0010 , qt00120) , (pb0011 , qt00110) , (pa1012 , qt00112) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc0112 , qt01112) , (pa0112 , qt01102) , tt) = λ
    { Q.V-v00 → xv00
    ; Q.V-v10 → xv10
    ; Q.V-v11 → xv11
    ; Q.V-v20 → xv20
    ; Q.V-v21 → xv21
    ; Q.V-e000 → xe000
    ; Q.V-e001 → xe001
    ; Q.V-e010 → xe010
    ; Q.V-e011 → xe011
    ; Q.V-e100 → xe100
    ; Q.V-e101 → xe101
    ; Q.V-e200 → xe200
    ; Q.V-e201 → xe201
    ; Q.V-f000 → xf000
    ; Q.V-f010 → xf010
    ; Q.V-f001 → xf001
    ; Q.V-f011 → xf011
    }

  edges : (d : Code Y) (e : Q.Edge) → vertices d (Q.source e) ≡ vertices d (Q.target e)
  edges (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe200 , pa2000) , (xe201 , pa2010) , (xf000 , pb0000) , (xf010 , pb0100) , (xf001 , pb0010) , (xf011 , pb0110) , (pc0001 , qt00001) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pa2001 , qt00021) , (pc0101 , qt01001) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pa2011 , qt01021) , (pc0011 , qt00101) , (pc0012 , qt00102) , (pb0012 , qt00121) , (pc0010 , qt00120) , (pb0011 , qt00110) , (pa1012 , qt00112) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc0112 , qt01112) , (pa0112 , qt01102) , tt) = λ
    { Q.E-a0001 → pa0001
    ; Q.E-a0002 → pa0002
    ; Q.E-a0011 → pa0011
    ; Q.E-a0012 → pa0012
    ; Q.E-a0101 → pa0101
    ; Q.E-a0102 → pa0102
    ; Q.E-a0111 → pa0111
    ; Q.E-a0112 → pa0112
    ; Q.E-a1000 → pa1000
    ; Q.E-a1002 → pa1002
    ; Q.E-a1010 → pa1010
    ; Q.E-a1012 → pa1012
    ; Q.E-a2000 → pa2000
    ; Q.E-a2001 → pa2001
    ; Q.E-a2010 → pa2010
    ; Q.E-a2011 → pa2011
    ; Q.E-b0000 → pb0000
    ; Q.E-c0000 → pc0000
    ; Q.E-b0001 → pb0001
    ; Q.E-c0001 → pc0001
    ; Q.E-b0002 → pb0002
    ; Q.E-c0002 → pc0002
    ; Q.E-b0100 → pb0100
    ; Q.E-c0100 → pc0100
    ; Q.E-b0101 → pb0101
    ; Q.E-c0101 → pc0101
    ; Q.E-b0102 → pb0102
    ; Q.E-c0102 → pc0102
    ; Q.E-b0010 → pb0010
    ; Q.E-c0010 → pc0010
    ; Q.E-b0011 → pb0011
    ; Q.E-c0011 → pc0011
    ; Q.E-b0012 → pb0012
    ; Q.E-c0012 → pc0012
    ; Q.E-b0110 → pb0110
    ; Q.E-c0110 → pc0110
    ; Q.E-b0111 → pb0111
    ; Q.E-c0111 → pc0111
    ; Q.E-b0112 → pb0112
    ; Q.E-c0112 → pc0112
    }

  chambers : (d : Code Y) (t : Q.Triangle) → M.Word (vertices d , edges d) t ≡ refl
  chambers (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe200 , pa2000) , (xe201 , pa2010) , (xf000 , pb0000) , (xf010 , pb0100) , (xf001 , pb0010) , (xf011 , pb0110) , (pc0001 , qt00001) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pa2001 , qt00021) , (pc0101 , qt01001) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pa2011 , qt01021) , (pc0011 , qt00101) , (pc0012 , qt00102) , (pb0012 , qt00121) , (pc0010 , qt00120) , (pb0011 , qt00110) , (pa1012 , qt00112) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc0112 , qt01112) , (pa0112 , qt01102) , tt) = λ
    { Q.F-t00001 → fst (triangle-square-equiv pa0001 pb0000 pc0001) qt00001
    ; Q.F-t00002 → fst (triangle-square-equiv pa0002 pb0000 pc0002) qt00002
    ; Q.F-t00010 → fst (triangle-square-equiv pa1000 pb0001 pc0000) qt00010
    ; Q.F-t00012 → fst (triangle-square-equiv pa1002 pb0001 pc0002) qt00012
    ; Q.F-t00020 → fst (triangle-square-equiv pa2000 pb0002 pc0000) qt00020
    ; Q.F-t00021 → fst (triangle-square-equiv pa2001 pb0002 pc0001) qt00021
    ; Q.F-t01001 → fst (triangle-square-equiv pa0101 pb0100 pc0101) qt01001
    ; Q.F-t01002 → fst (triangle-square-equiv pa0102 pb0100 pc0102) qt01002
    ; Q.F-t01010 → fst (triangle-square-equiv pa1000 pb0101 pc0100) qt01010
    ; Q.F-t01012 → fst (triangle-square-equiv pa1002 pb0101 pc0102) qt01012
    ; Q.F-t01020 → fst (triangle-square-equiv pa2010 pb0102 pc0100) qt01020
    ; Q.F-t01021 → fst (triangle-square-equiv pa2011 pb0102 pc0101) qt01021
    ; Q.F-t00101 → fst (triangle-square-equiv pa0011 pb0010 pc0011) qt00101
    ; Q.F-t00102 → fst (triangle-square-equiv pa0012 pb0010 pc0012) qt00102
    ; Q.F-t00110 → fst (triangle-square-equiv pa1010 pb0011 pc0010) qt00110
    ; Q.F-t00112 → fst (triangle-square-equiv pa1012 pb0011 pc0012) qt00112
    ; Q.F-t00120 → fst (triangle-square-equiv pa2000 pb0012 pc0010) qt00120
    ; Q.F-t00121 → fst (triangle-square-equiv pa2001 pb0012 pc0011) qt00121
    ; Q.F-t01101 → fst (triangle-square-equiv pa0111 pb0110 pc0111) qt01101
    ; Q.F-t01102 → fst (triangle-square-equiv pa0112 pb0110 pc0112) qt01102
    ; Q.F-t01110 → fst (triangle-square-equiv pa1010 pb0111 pc0110) qt01110
    ; Q.F-t01112 → fst (triangle-square-equiv pa1012 pb0111 pc0112) qt01112
    ; Q.F-t01120 → fst (triangle-square-equiv pa2010 pb0112 pc0110) qt01120
    ; Q.F-t01121 → fst (triangle-square-equiv pa2011 pb0112 pc0111) qt01121
    }

  encode : M.Cells → Code Y
  encode ((v , e) , h) =
    v Q.V-v00 ,
    (v Q.V-e100 , e Q.E-a1000) ,
    (v Q.V-v20 , e Q.E-a1002) ,
    (v Q.V-e000 , e Q.E-a0002) ,
    (v Q.V-v10 , e Q.E-a0001) ,
    (v Q.V-e001 , e Q.E-a0011) ,
    (v Q.V-v21 , e Q.E-a0012) ,
    (v Q.V-e010 , e Q.E-a0102) ,
    (v Q.V-v11 , e Q.E-a0101) ,
    (v Q.V-e011 , e Q.E-a0111) ,
    (v Q.V-e101 , e Q.E-a1010) ,
    (v Q.V-e200 , e Q.E-a2000) ,
    (v Q.V-e201 , e Q.E-a2010) ,
    (v Q.V-f000 , e Q.E-b0000) ,
    (v Q.V-f010 , e Q.E-b0100) ,
    (v Q.V-f001 , e Q.E-b0010) ,
    (v Q.V-f011 , e Q.E-b0110) ,
    (e Q.E-c0001 , invEq (triangle-square-equiv (e Q.E-a0001) (e Q.E-b0000) (e Q.E-c0001)) (h Q.F-t00001)) ,
    (e Q.E-c0002 , invEq (triangle-square-equiv (e Q.E-a0002) (e Q.E-b0000) (e Q.E-c0002)) (h Q.F-t00002)) ,
    (e Q.E-b0001 , invEq (triangle-square-equiv (e Q.E-a1002) (e Q.E-b0001) (e Q.E-c0002)) (h Q.F-t00012)) ,
    (e Q.E-c0000 , invEq (triangle-square-equiv (e Q.E-a1000) (e Q.E-b0001) (e Q.E-c0000)) (h Q.F-t00010)) ,
    (e Q.E-b0002 , invEq (triangle-square-equiv (e Q.E-a2000) (e Q.E-b0002) (e Q.E-c0000)) (h Q.F-t00020)) ,
    (e Q.E-a2001 , invEq (triangle-square-equiv (e Q.E-a2001) (e Q.E-b0002) (e Q.E-c0001)) (h Q.F-t00021)) ,
    (e Q.E-c0101 , invEq (triangle-square-equiv (e Q.E-a0101) (e Q.E-b0100) (e Q.E-c0101)) (h Q.F-t01001)) ,
    (e Q.E-c0102 , invEq (triangle-square-equiv (e Q.E-a0102) (e Q.E-b0100) (e Q.E-c0102)) (h Q.F-t01002)) ,
    (e Q.E-b0101 , invEq (triangle-square-equiv (e Q.E-a1002) (e Q.E-b0101) (e Q.E-c0102)) (h Q.F-t01012)) ,
    (e Q.E-c0100 , invEq (triangle-square-equiv (e Q.E-a1000) (e Q.E-b0101) (e Q.E-c0100)) (h Q.F-t01010)) ,
    (e Q.E-b0102 , invEq (triangle-square-equiv (e Q.E-a2010) (e Q.E-b0102) (e Q.E-c0100)) (h Q.F-t01020)) ,
    (e Q.E-a2011 , invEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0102) (e Q.E-c0101)) (h Q.F-t01021)) ,
    (e Q.E-c0011 , invEq (triangle-square-equiv (e Q.E-a0011) (e Q.E-b0010) (e Q.E-c0011)) (h Q.F-t00101)) ,
    (e Q.E-c0012 , invEq (triangle-square-equiv (e Q.E-a0012) (e Q.E-b0010) (e Q.E-c0012)) (h Q.F-t00102)) ,
    (e Q.E-b0012 , invEq (triangle-square-equiv (e Q.E-a2001) (e Q.E-b0012) (e Q.E-c0011)) (h Q.F-t00121)) ,
    (e Q.E-c0010 , invEq (triangle-square-equiv (e Q.E-a2000) (e Q.E-b0012) (e Q.E-c0010)) (h Q.F-t00120)) ,
    (e Q.E-b0011 , invEq (triangle-square-equiv (e Q.E-a1010) (e Q.E-b0011) (e Q.E-c0010)) (h Q.F-t00110)) ,
    (e Q.E-a1012 , invEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0011) (e Q.E-c0012)) (h Q.F-t00112)) ,
    (e Q.E-c0111 , invEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b0110) (e Q.E-c0111)) (h Q.F-t01101)) ,
    (e Q.E-b0112 , invEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0112) (e Q.E-c0111)) (h Q.F-t01121)) ,
    (e Q.E-c0110 , invEq (triangle-square-equiv (e Q.E-a2010) (e Q.E-b0112) (e Q.E-c0110)) (h Q.F-t01120)) ,
    (e Q.E-b0111 , invEq (triangle-square-equiv (e Q.E-a1010) (e Q.E-b0111) (e Q.E-c0110)) (h Q.F-t01110)) ,
    (e Q.E-c0112 , invEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0111) (e Q.E-c0112)) (h Q.F-t01112)) ,
    (e Q.E-a0112 , invEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b0110) (e Q.E-c0112)) (h Q.F-t01102)) ,
    tt

  decode : Code Y → M.Cells
  decode d = (vertices d , edges d) , chambers d

  vertices-eta : (w : M.Cells) → vertices (encode w) ≡ fst (fst w)
  vertices-eta ((v , e) , h) i Q.V-v00 = v Q.V-v00
  vertices-eta ((v , e) , h) i Q.V-v10 = v Q.V-v10
  vertices-eta ((v , e) , h) i Q.V-v11 = v Q.V-v11
  vertices-eta ((v , e) , h) i Q.V-v20 = v Q.V-v20
  vertices-eta ((v , e) , h) i Q.V-v21 = v Q.V-v21
  vertices-eta ((v , e) , h) i Q.V-e000 = v Q.V-e000
  vertices-eta ((v , e) , h) i Q.V-e001 = v Q.V-e001
  vertices-eta ((v , e) , h) i Q.V-e010 = v Q.V-e010
  vertices-eta ((v , e) , h) i Q.V-e011 = v Q.V-e011
  vertices-eta ((v , e) , h) i Q.V-e100 = v Q.V-e100
  vertices-eta ((v , e) , h) i Q.V-e101 = v Q.V-e101
  vertices-eta ((v , e) , h) i Q.V-e200 = v Q.V-e200
  vertices-eta ((v , e) , h) i Q.V-e201 = v Q.V-e201
  vertices-eta ((v , e) , h) i Q.V-f000 = v Q.V-f000
  vertices-eta ((v , e) , h) i Q.V-f010 = v Q.V-f010
  vertices-eta ((v , e) , h) i Q.V-f001 = v Q.V-f001
  vertices-eta ((v , e) , h) i Q.V-f011 = v Q.V-f011

  edges-eta : (w : M.Cells) → PathP (λ i → (e : Q.Edge) → vertices-eta w i (Q.source e) ≡ vertices-eta w i (Q.target e)) (edges (encode w)) (snd (fst w))
  edges-eta ((v , e) , h) i Q.E-a0001 = e Q.E-a0001
  edges-eta ((v , e) , h) i Q.E-a0002 = e Q.E-a0002
  edges-eta ((v , e) , h) i Q.E-a0011 = e Q.E-a0011
  edges-eta ((v , e) , h) i Q.E-a0012 = e Q.E-a0012
  edges-eta ((v , e) , h) i Q.E-a0101 = e Q.E-a0101
  edges-eta ((v , e) , h) i Q.E-a0102 = e Q.E-a0102
  edges-eta ((v , e) , h) i Q.E-a0111 = e Q.E-a0111
  edges-eta ((v , e) , h) i Q.E-a0112 = e Q.E-a0112
  edges-eta ((v , e) , h) i Q.E-a1000 = e Q.E-a1000
  edges-eta ((v , e) , h) i Q.E-a1002 = e Q.E-a1002
  edges-eta ((v , e) , h) i Q.E-a1010 = e Q.E-a1010
  edges-eta ((v , e) , h) i Q.E-a1012 = e Q.E-a1012
  edges-eta ((v , e) , h) i Q.E-a2000 = e Q.E-a2000
  edges-eta ((v , e) , h) i Q.E-a2001 = e Q.E-a2001
  edges-eta ((v , e) , h) i Q.E-a2010 = e Q.E-a2010
  edges-eta ((v , e) , h) i Q.E-a2011 = e Q.E-a2011
  edges-eta ((v , e) , h) i Q.E-b0000 = e Q.E-b0000
  edges-eta ((v , e) , h) i Q.E-c0000 = e Q.E-c0000
  edges-eta ((v , e) , h) i Q.E-b0001 = e Q.E-b0001
  edges-eta ((v , e) , h) i Q.E-c0001 = e Q.E-c0001
  edges-eta ((v , e) , h) i Q.E-b0002 = e Q.E-b0002
  edges-eta ((v , e) , h) i Q.E-c0002 = e Q.E-c0002
  edges-eta ((v , e) , h) i Q.E-b0100 = e Q.E-b0100
  edges-eta ((v , e) , h) i Q.E-c0100 = e Q.E-c0100
  edges-eta ((v , e) , h) i Q.E-b0101 = e Q.E-b0101
  edges-eta ((v , e) , h) i Q.E-c0101 = e Q.E-c0101
  edges-eta ((v , e) , h) i Q.E-b0102 = e Q.E-b0102
  edges-eta ((v , e) , h) i Q.E-c0102 = e Q.E-c0102
  edges-eta ((v , e) , h) i Q.E-b0010 = e Q.E-b0010
  edges-eta ((v , e) , h) i Q.E-c0010 = e Q.E-c0010
  edges-eta ((v , e) , h) i Q.E-b0011 = e Q.E-b0011
  edges-eta ((v , e) , h) i Q.E-c0011 = e Q.E-c0011
  edges-eta ((v , e) , h) i Q.E-b0012 = e Q.E-b0012
  edges-eta ((v , e) , h) i Q.E-c0012 = e Q.E-c0012
  edges-eta ((v , e) , h) i Q.E-b0110 = e Q.E-b0110
  edges-eta ((v , e) , h) i Q.E-c0110 = e Q.E-c0110
  edges-eta ((v , e) , h) i Q.E-b0111 = e Q.E-b0111
  edges-eta ((v , e) , h) i Q.E-c0111 = e Q.E-c0111
  edges-eta ((v , e) , h) i Q.E-b0112 = e Q.E-b0112
  edges-eta ((v , e) , h) i Q.E-c0112 = e Q.E-c0112

  chambers-eta : (w : M.Cells) → PathP (λ i → (t : Q.Triangle) → M.Word (vertices-eta w i , edges-eta w i) t ≡ refl) (chambers (encode w)) (snd w)
  chambers-eta ((v , e) , h) i Q.F-t00001 = secEq (triangle-square-equiv (e Q.E-a0001) (e Q.E-b0000) (e Q.E-c0001)) (h Q.F-t00001) i
  chambers-eta ((v , e) , h) i Q.F-t00002 = secEq (triangle-square-equiv (e Q.E-a0002) (e Q.E-b0000) (e Q.E-c0002)) (h Q.F-t00002) i
  chambers-eta ((v , e) , h) i Q.F-t00010 = secEq (triangle-square-equiv (e Q.E-a1000) (e Q.E-b0001) (e Q.E-c0000)) (h Q.F-t00010) i
  chambers-eta ((v , e) , h) i Q.F-t00012 = secEq (triangle-square-equiv (e Q.E-a1002) (e Q.E-b0001) (e Q.E-c0002)) (h Q.F-t00012) i
  chambers-eta ((v , e) , h) i Q.F-t00020 = secEq (triangle-square-equiv (e Q.E-a2000) (e Q.E-b0002) (e Q.E-c0000)) (h Q.F-t00020) i
  chambers-eta ((v , e) , h) i Q.F-t00021 = secEq (triangle-square-equiv (e Q.E-a2001) (e Q.E-b0002) (e Q.E-c0001)) (h Q.F-t00021) i
  chambers-eta ((v , e) , h) i Q.F-t01001 = secEq (triangle-square-equiv (e Q.E-a0101) (e Q.E-b0100) (e Q.E-c0101)) (h Q.F-t01001) i
  chambers-eta ((v , e) , h) i Q.F-t01002 = secEq (triangle-square-equiv (e Q.E-a0102) (e Q.E-b0100) (e Q.E-c0102)) (h Q.F-t01002) i
  chambers-eta ((v , e) , h) i Q.F-t01010 = secEq (triangle-square-equiv (e Q.E-a1000) (e Q.E-b0101) (e Q.E-c0100)) (h Q.F-t01010) i
  chambers-eta ((v , e) , h) i Q.F-t01012 = secEq (triangle-square-equiv (e Q.E-a1002) (e Q.E-b0101) (e Q.E-c0102)) (h Q.F-t01012) i
  chambers-eta ((v , e) , h) i Q.F-t01020 = secEq (triangle-square-equiv (e Q.E-a2010) (e Q.E-b0102) (e Q.E-c0100)) (h Q.F-t01020) i
  chambers-eta ((v , e) , h) i Q.F-t01021 = secEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0102) (e Q.E-c0101)) (h Q.F-t01021) i
  chambers-eta ((v , e) , h) i Q.F-t00101 = secEq (triangle-square-equiv (e Q.E-a0011) (e Q.E-b0010) (e Q.E-c0011)) (h Q.F-t00101) i
  chambers-eta ((v , e) , h) i Q.F-t00102 = secEq (triangle-square-equiv (e Q.E-a0012) (e Q.E-b0010) (e Q.E-c0012)) (h Q.F-t00102) i
  chambers-eta ((v , e) , h) i Q.F-t00110 = secEq (triangle-square-equiv (e Q.E-a1010) (e Q.E-b0011) (e Q.E-c0010)) (h Q.F-t00110) i
  chambers-eta ((v , e) , h) i Q.F-t00112 = secEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0011) (e Q.E-c0012)) (h Q.F-t00112) i
  chambers-eta ((v , e) , h) i Q.F-t00120 = secEq (triangle-square-equiv (e Q.E-a2000) (e Q.E-b0012) (e Q.E-c0010)) (h Q.F-t00120) i
  chambers-eta ((v , e) , h) i Q.F-t00121 = secEq (triangle-square-equiv (e Q.E-a2001) (e Q.E-b0012) (e Q.E-c0011)) (h Q.F-t00121) i
  chambers-eta ((v , e) , h) i Q.F-t01101 = secEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b0110) (e Q.E-c0111)) (h Q.F-t01101) i
  chambers-eta ((v , e) , h) i Q.F-t01102 = secEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b0110) (e Q.E-c0112)) (h Q.F-t01102) i
  chambers-eta ((v , e) , h) i Q.F-t01110 = secEq (triangle-square-equiv (e Q.E-a1010) (e Q.E-b0111) (e Q.E-c0110)) (h Q.F-t01110) i
  chambers-eta ((v , e) , h) i Q.F-t01112 = secEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0111) (e Q.E-c0112)) (h Q.F-t01112) i
  chambers-eta ((v , e) , h) i Q.F-t01120 = secEq (triangle-square-equiv (e Q.E-a2010) (e Q.E-b0112) (e Q.E-c0110)) (h Q.F-t01120) i
  chambers-eta ((v , e) , h) i Q.F-t01121 = secEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0112) (e Q.E-c0111)) (h Q.F-t01121) i

  code-Iso : Iso M.Cells (Code Y)
  code-Iso .Iso.fun = encode
  code-Iso .Iso.inv = decode
  code-Iso .Iso.sec (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe200 , pa2000) , (xe201 , pa2010) , (xf000 , pb0000) , (xf010 , pb0100) , (xf001 , pb0010) , (xf011 , pb0110) , (pc0001 , qt00001) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pa2001 , qt00021) , (pc0101 , qt01001) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pa2011 , qt01021) , (pc0011 , qt00101) , (pc0012 , qt00102) , (pb0012 , qt00121) , (pc0010 , qt00120) , (pb0011 , qt00110) , (pa1012 , qt00112) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc0112 , qt01112) , (pa0112 , qt01102) , tt) i =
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
    (xe200 , pa2000) ,
    (xe201 , pa2010) ,
    (xf000 , pb0000) ,
    (xf010 , pb0100) ,
    (xf001 , pb0010) ,
    (xf011 , pb0110) ,
    (pc0001 , retEq (triangle-square-equiv pa0001 pb0000 pc0001) qt00001 i) ,
    (pc0002 , retEq (triangle-square-equiv pa0002 pb0000 pc0002) qt00002 i) ,
    (pb0001 , retEq (triangle-square-equiv pa1002 pb0001 pc0002) qt00012 i) ,
    (pc0000 , retEq (triangle-square-equiv pa1000 pb0001 pc0000) qt00010 i) ,
    (pb0002 , retEq (triangle-square-equiv pa2000 pb0002 pc0000) qt00020 i) ,
    (pa2001 , retEq (triangle-square-equiv pa2001 pb0002 pc0001) qt00021 i) ,
    (pc0101 , retEq (triangle-square-equiv pa0101 pb0100 pc0101) qt01001 i) ,
    (pc0102 , retEq (triangle-square-equiv pa0102 pb0100 pc0102) qt01002 i) ,
    (pb0101 , retEq (triangle-square-equiv pa1002 pb0101 pc0102) qt01012 i) ,
    (pc0100 , retEq (triangle-square-equiv pa1000 pb0101 pc0100) qt01010 i) ,
    (pb0102 , retEq (triangle-square-equiv pa2010 pb0102 pc0100) qt01020 i) ,
    (pa2011 , retEq (triangle-square-equiv pa2011 pb0102 pc0101) qt01021 i) ,
    (pc0011 , retEq (triangle-square-equiv pa0011 pb0010 pc0011) qt00101 i) ,
    (pc0012 , retEq (triangle-square-equiv pa0012 pb0010 pc0012) qt00102 i) ,
    (pb0012 , retEq (triangle-square-equiv pa2001 pb0012 pc0011) qt00121 i) ,
    (pc0010 , retEq (triangle-square-equiv pa2000 pb0012 pc0010) qt00120 i) ,
    (pb0011 , retEq (triangle-square-equiv pa1010 pb0011 pc0010) qt00110 i) ,
    (pa1012 , retEq (triangle-square-equiv pa1012 pb0011 pc0012) qt00112 i) ,
    (pc0111 , retEq (triangle-square-equiv pa0111 pb0110 pc0111) qt01101 i) ,
    (pb0112 , retEq (triangle-square-equiv pa2011 pb0112 pc0111) qt01121 i) ,
    (pc0110 , retEq (triangle-square-equiv pa2010 pb0112 pc0110) qt01120 i) ,
    (pb0111 , retEq (triangle-square-equiv pa1010 pb0111 pc0110) qt01110 i) ,
    (pc0112 , retEq (triangle-square-equiv pa1012 pb0111 pc0112) qt01112 i) ,
    (pa0112 , retEq (triangle-square-equiv pa0112 pb0110 pc0112) qt01102 i) ,
    tt
  code-Iso .Iso.ret w i = (vertices-eta w i , edges-eta w i) , chambers-eta w i

  abstract
    maps-code-equiv : (Q.Cap → Y) ≃ Code Y
    maps-code-equiv = compEquiv M.cells-equiv (isoToEquiv code-Iso)

    maps-code-vertex : (h : Q.Cap → Y) → fst (fst maps-code-equiv h) ≡ h Q.root
    maps-code-vertex h = refl
