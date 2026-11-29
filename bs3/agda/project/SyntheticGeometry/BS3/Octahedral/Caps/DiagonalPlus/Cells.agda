{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Caps.DiagonalPlus.Cells where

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
import SyntheticGeometry.BS3.Octahedral.Caps.DiagonalPlus.Presentation as Q

private
  variable ℓ : Level

Code : (Y : Type ℓ) → Type ℓ
Code Y =
  Σ[ xv01 ∈ Y ]
  Σ[ za1100 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe110 = fst za1100; pa1100 = snd za1100 in
  Σ[ za1110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe111 = fst za1110; pa1110 = snd za1110 in
  Σ[ za1112 ∈ (Σ[ x ∈ Y ] x ≡ xe111) ]
  let xv21 = fst za1112; pa1112 = snd za1112 in
  Σ[ za0012 ∈ (Σ[ x ∈ Y ] xv21 ≡ x) ]
  let xe001 = fst za0012; pa0012 = snd za0012 in
  Σ[ za0112 ∈ (Σ[ x ∈ Y ] xv21 ≡ x) ]
  let xe011 = fst za0112; pa0112 = snd za0112 in
  Σ[ za0111 ∈ (Σ[ x ∈ Y ] x ≡ xe011) ]
  let xv11 = fst za0111; pa0111 = snd za0111 in
  Σ[ za0101 ∈ (Σ[ x ∈ Y ] xv11 ≡ x) ]
  let xe010 = fst za0101; pa0101 = snd za0101 in
  Σ[ za1012 ∈ (Σ[ x ∈ Y ] xv21 ≡ x) ]
  let xe101 = fst za1012; pa1012 = snd za1012 in
  Σ[ za2011 ∈ (Σ[ x ∈ Y ] xv11 ≡ x) ]
  let xe201 = fst za2011; pa2011 = snd za2011 in
  Σ[ za2100 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe210 = fst za2100; pa2100 = snd za2100 in
  Σ[ za2110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe211 = fst za2110; pa2110 = snd za2110 in
  Σ[ zc1000 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xf100 = fst zc1000; pc1000 = snd zc1000 in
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
  Σ[ zb1001 ∈ LastPair pa1100 pc1000 ]
  let pb1001 = fst zb1001; qt10010 = snd zb1001 in
  Σ[ zb1002 ∈ LastPair pa2100 pc1000 ]
  let pb1002 = fst zb1002; qt10020 = snd zb1002 in
  Σ[ zc0101 ∈ LongPair pa0101 pb0100 ]
  let pc0101 = fst zc0101; qt01001 = snd zc0101 in
  Σ[ zb0102 ∈ LastPair pa2011 pc0101 ]
  let pb0102 = fst zb0102; qt01021 = snd zb0102 in
  Σ[ zc1101 ∈ LongPair pa0101 pb1100 ]
  let pc1101 = fst zc1101; qt11001 = snd zc1101 in
  Σ[ zc0012 ∈ LongPair pa0012 pb0010 ]
  let pc0012 = fst zc0012; qt00102 = snd zc0012 in
  Σ[ zb0011 ∈ LastPair pa1012 pc0012 ]
  let pb0011 = fst zb0011; qt00112 = snd zb0011 in
  Σ[ zc1012 ∈ LongPair pa0012 pb1010 ]
  let pc1012 = fst zc1012; qt10102 = snd zc1012 in
  Σ[ zb1011 ∈ LastPair pa1112 pc1012 ]
  let pb1011 = fst zb1011; qt10112 = snd zb1011 in
  Σ[ zc1010 ∈ LongPair pa1110 pb1011 ]
  let pc1010 = fst zc1010; qt10110 = snd zc1010 in
  Σ[ zb1012 ∈ LastPair pa2100 pc1010 ]
  let pb1012 = fst zb1012; qt10120 = snd zb1012 in
  Σ[ zc0111 ∈ LongPair pa0111 pb0110 ]
  let pc0111 = fst zc0111; qt01101 = snd zc0111 in
  Σ[ zc0112 ∈ LongPair pa0112 pb0110 ]
  let pc0112 = fst zc0112; qt01102 = snd zc0112 in
  Σ[ zb0111 ∈ LastPair pa1012 pc0112 ]
  let pb0111 = fst zb0111; qt01112 = snd zb0111 in
  Σ[ zb0112 ∈ LastPair pa2011 pc0111 ]
  let pb0112 = fst zb0112; qt01121 = snd zb0112 in
  Σ[ zc1111 ∈ LongPair pa0111 pb1110 ]
  let pc1111 = fst zc1111; qt11101 = snd zc1111 in
  Σ[ zc1112 ∈ LongPair pa0112 pb1110 ]
  let pc1112 = fst zc1112; qt11102 = snd zc1112 in
  Σ[ zb1111 ∈ LastPair pa1112 pc1112 ]
  let pb1111 = fst zb1111; qt11112 = snd zb1111 in
  Σ[ zc1110 ∈ LongPair pa1110 pb1111 ]
  let pc1110 = fst zc1110; qt11110 = snd zc1110 in
  Σ[ zb1112 ∈ LastPair pa2110 pc1110 ]
  let pb1112 = fst zb1112; qt11120 = snd zb1112 in
  Σ[ za2111 ∈ FirstPair pb1112 pc1111 ]
  let pa2111 = fst za2111; qt11121 = snd za2111 in
  Σ[ zb1102 ∈ LastPair pa2111 pc1101 ]
  let pb1102 = fst zb1102; qt11021 = snd zb1102 in
  Σ[ zc1100 ∈ LongPair pa2110 pb1102 ]
  let pc1100 = fst zc1100; qt11020 = snd zc1100 in
  Σ[ zb1101 ∈ LastPair pa1100 pc1100 ]
  let pb1101 = fst zb1101; qt11010 = snd zb1101 in
  Unit

module Maps {ℓ : Level} (Y : Type ℓ) where
  module M = MappingOut Q.presentation Y

  vertices : Code Y → Q.Vertex → Y
  vertices (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xv21 , pa1112) , (xe001 , pa0012) , (xe011 , pa0112) , (xv11 , pa0111) , (xe010 , pa0101) , (xe101 , pa1012) , (xe201 , pa2011) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pc0101 , qt01001) , (pb0102 , qt01021) , (pc1101 , qt11001) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc1012 , qt10102) , (pb1011 , qt10112) , (pc1010 , qt10110) , (pb1012 , qt10120) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pb0111 , qt01112) , (pb0112 , qt01121) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , (pb1102 , qt11021) , (pc1100 , qt11020) , (pb1101 , qt11010) , tt) = λ
    { Q.V-v01 → xv01
    ; Q.V-v11 → xv11
    ; Q.V-v21 → xv21
    ; Q.V-e001 → xe001
    ; Q.V-e010 → xe010
    ; Q.V-e011 → xe011
    ; Q.V-e101 → xe101
    ; Q.V-e110 → xe110
    ; Q.V-e111 → xe111
    ; Q.V-e201 → xe201
    ; Q.V-e210 → xe210
    ; Q.V-e211 → xe211
    ; Q.V-f100 → xf100
    ; Q.V-f010 → xf010
    ; Q.V-f110 → xf110
    ; Q.V-f001 → xf001
    ; Q.V-f101 → xf101
    ; Q.V-f011 → xf011
    ; Q.V-f111 → xf111
    }

  edges : (d : Code Y) (e : Q.Edge) → vertices d (Q.source e) ≡ vertices d (Q.target e)
  edges (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xv21 , pa1112) , (xe001 , pa0012) , (xe011 , pa0112) , (xv11 , pa0111) , (xe010 , pa0101) , (xe101 , pa1012) , (xe201 , pa2011) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pc0101 , qt01001) , (pb0102 , qt01021) , (pc1101 , qt11001) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc1012 , qt10102) , (pb1011 , qt10112) , (pc1010 , qt10110) , (pb1012 , qt10120) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pb0111 , qt01112) , (pb0112 , qt01121) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , (pb1102 , qt11021) , (pc1100 , qt11020) , (pb1101 , qt11010) , tt) = λ
    { Q.E-a0012 → pa0012
    ; Q.E-a0101 → pa0101
    ; Q.E-a0111 → pa0111
    ; Q.E-a0112 → pa0112
    ; Q.E-a1012 → pa1012
    ; Q.E-a1100 → pa1100
    ; Q.E-a1110 → pa1110
    ; Q.E-a1112 → pa1112
    ; Q.E-a2011 → pa2011
    ; Q.E-a2100 → pa2100
    ; Q.E-a2110 → pa2110
    ; Q.E-a2111 → pa2111
    ; Q.E-c1000 → pc1000
    ; Q.E-b1001 → pb1001
    ; Q.E-b1002 → pb1002
    ; Q.E-b0100 → pb0100
    ; Q.E-c0101 → pc0101
    ; Q.E-b0102 → pb0102
    ; Q.E-b1100 → pb1100
    ; Q.E-c1100 → pc1100
    ; Q.E-b1101 → pb1101
    ; Q.E-c1101 → pc1101
    ; Q.E-b1102 → pb1102
    ; Q.E-b0010 → pb0010
    ; Q.E-b0011 → pb0011
    ; Q.E-c0012 → pc0012
    ; Q.E-b1010 → pb1010
    ; Q.E-c1010 → pc1010
    ; Q.E-b1011 → pb1011
    ; Q.E-b1012 → pb1012
    ; Q.E-c1012 → pc1012
    ; Q.E-b0110 → pb0110
    ; Q.E-b0111 → pb0111
    ; Q.E-c0111 → pc0111
    ; Q.E-b0112 → pb0112
    ; Q.E-c0112 → pc0112
    ; Q.E-b1110 → pb1110
    ; Q.E-c1110 → pc1110
    ; Q.E-b1111 → pb1111
    ; Q.E-c1111 → pc1111
    ; Q.E-b1112 → pb1112
    ; Q.E-c1112 → pc1112
    }

  chambers : (d : Code Y) (t : Q.Triangle) → M.Word (vertices d , edges d) t ≡ refl
  chambers (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xv21 , pa1112) , (xe001 , pa0012) , (xe011 , pa0112) , (xv11 , pa0111) , (xe010 , pa0101) , (xe101 , pa1012) , (xe201 , pa2011) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pc0101 , qt01001) , (pb0102 , qt01021) , (pc1101 , qt11001) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc1012 , qt10102) , (pb1011 , qt10112) , (pc1010 , qt10110) , (pb1012 , qt10120) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pb0111 , qt01112) , (pb0112 , qt01121) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , (pb1102 , qt11021) , (pc1100 , qt11020) , (pb1101 , qt11010) , tt) = λ
    { Q.F-t10010 → fst (triangle-square-equiv pa1100 pb1001 pc1000) qt10010
    ; Q.F-t10020 → fst (triangle-square-equiv pa2100 pb1002 pc1000) qt10020
    ; Q.F-t01001 → fst (triangle-square-equiv pa0101 pb0100 pc0101) qt01001
    ; Q.F-t01021 → fst (triangle-square-equiv pa2011 pb0102 pc0101) qt01021
    ; Q.F-t11001 → fst (triangle-square-equiv pa0101 pb1100 pc1101) qt11001
    ; Q.F-t11010 → fst (triangle-square-equiv pa1100 pb1101 pc1100) qt11010
    ; Q.F-t11020 → fst (triangle-square-equiv pa2110 pb1102 pc1100) qt11020
    ; Q.F-t11021 → fst (triangle-square-equiv pa2111 pb1102 pc1101) qt11021
    ; Q.F-t00102 → fst (triangle-square-equiv pa0012 pb0010 pc0012) qt00102
    ; Q.F-t00112 → fst (triangle-square-equiv pa1012 pb0011 pc0012) qt00112
    ; Q.F-t10102 → fst (triangle-square-equiv pa0012 pb1010 pc1012) qt10102
    ; Q.F-t10110 → fst (triangle-square-equiv pa1110 pb1011 pc1010) qt10110
    ; Q.F-t10112 → fst (triangle-square-equiv pa1112 pb1011 pc1012) qt10112
    ; Q.F-t10120 → fst (triangle-square-equiv pa2100 pb1012 pc1010) qt10120
    ; Q.F-t01101 → fst (triangle-square-equiv pa0111 pb0110 pc0111) qt01101
    ; Q.F-t01102 → fst (triangle-square-equiv pa0112 pb0110 pc0112) qt01102
    ; Q.F-t01112 → fst (triangle-square-equiv pa1012 pb0111 pc0112) qt01112
    ; Q.F-t01121 → fst (triangle-square-equiv pa2011 pb0112 pc0111) qt01121
    ; Q.F-t11101 → fst (triangle-square-equiv pa0111 pb1110 pc1111) qt11101
    ; Q.F-t11102 → fst (triangle-square-equiv pa0112 pb1110 pc1112) qt11102
    ; Q.F-t11110 → fst (triangle-square-equiv pa1110 pb1111 pc1110) qt11110
    ; Q.F-t11112 → fst (triangle-square-equiv pa1112 pb1111 pc1112) qt11112
    ; Q.F-t11120 → fst (triangle-square-equiv pa2110 pb1112 pc1110) qt11120
    ; Q.F-t11121 → fst (triangle-square-equiv pa2111 pb1112 pc1111) qt11121
    }

  encode : M.Cells → Code Y
  encode ((v , e) , h) =
    v Q.V-v01 ,
    (v Q.V-e110 , e Q.E-a1100) ,
    (v Q.V-e111 , e Q.E-a1110) ,
    (v Q.V-v21 , e Q.E-a1112) ,
    (v Q.V-e001 , e Q.E-a0012) ,
    (v Q.V-e011 , e Q.E-a0112) ,
    (v Q.V-v11 , e Q.E-a0111) ,
    (v Q.V-e010 , e Q.E-a0101) ,
    (v Q.V-e101 , e Q.E-a1012) ,
    (v Q.V-e201 , e Q.E-a2011) ,
    (v Q.V-e210 , e Q.E-a2100) ,
    (v Q.V-e211 , e Q.E-a2110) ,
    (v Q.V-f100 , e Q.E-c1000) ,
    (v Q.V-f010 , e Q.E-b0100) ,
    (v Q.V-f110 , e Q.E-b1100) ,
    (v Q.V-f001 , e Q.E-b0010) ,
    (v Q.V-f101 , e Q.E-b1010) ,
    (v Q.V-f011 , e Q.E-b0110) ,
    (v Q.V-f111 , e Q.E-b1110) ,
    (e Q.E-b1001 , invEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1001) (e Q.E-c1000)) (h Q.F-t10010)) ,
    (e Q.E-b1002 , invEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1002) (e Q.E-c1000)) (h Q.F-t10020)) ,
    (e Q.E-c0101 , invEq (triangle-square-equiv (e Q.E-a0101) (e Q.E-b0100) (e Q.E-c0101)) (h Q.F-t01001)) ,
    (e Q.E-b0102 , invEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0102) (e Q.E-c0101)) (h Q.F-t01021)) ,
    (e Q.E-c1101 , invEq (triangle-square-equiv (e Q.E-a0101) (e Q.E-b1100) (e Q.E-c1101)) (h Q.F-t11001)) ,
    (e Q.E-c0012 , invEq (triangle-square-equiv (e Q.E-a0012) (e Q.E-b0010) (e Q.E-c0012)) (h Q.F-t00102)) ,
    (e Q.E-b0011 , invEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0011) (e Q.E-c0012)) (h Q.F-t00112)) ,
    (e Q.E-c1012 , invEq (triangle-square-equiv (e Q.E-a0012) (e Q.E-b1010) (e Q.E-c1012)) (h Q.F-t10102)) ,
    (e Q.E-b1011 , invEq (triangle-square-equiv (e Q.E-a1112) (e Q.E-b1011) (e Q.E-c1012)) (h Q.F-t10112)) ,
    (e Q.E-c1010 , invEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1011) (e Q.E-c1010)) (h Q.F-t10110)) ,
    (e Q.E-b1012 , invEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1012) (e Q.E-c1010)) (h Q.F-t10120)) ,
    (e Q.E-c0111 , invEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b0110) (e Q.E-c0111)) (h Q.F-t01101)) ,
    (e Q.E-c0112 , invEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b0110) (e Q.E-c0112)) (h Q.F-t01102)) ,
    (e Q.E-b0111 , invEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0111) (e Q.E-c0112)) (h Q.F-t01112)) ,
    (e Q.E-b0112 , invEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0112) (e Q.E-c0111)) (h Q.F-t01121)) ,
    (e Q.E-c1111 , invEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b1110) (e Q.E-c1111)) (h Q.F-t11101)) ,
    (e Q.E-c1112 , invEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b1110) (e Q.E-c1112)) (h Q.F-t11102)) ,
    (e Q.E-b1111 , invEq (triangle-square-equiv (e Q.E-a1112) (e Q.E-b1111) (e Q.E-c1112)) (h Q.F-t11112)) ,
    (e Q.E-c1110 , invEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1111) (e Q.E-c1110)) (h Q.F-t11110)) ,
    (e Q.E-b1112 , invEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1112) (e Q.E-c1110)) (h Q.F-t11120)) ,
    (e Q.E-a2111 , invEq (triangle-square-equiv (e Q.E-a2111) (e Q.E-b1112) (e Q.E-c1111)) (h Q.F-t11121)) ,
    (e Q.E-b1102 , invEq (triangle-square-equiv (e Q.E-a2111) (e Q.E-b1102) (e Q.E-c1101)) (h Q.F-t11021)) ,
    (e Q.E-c1100 , invEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1102) (e Q.E-c1100)) (h Q.F-t11020)) ,
    (e Q.E-b1101 , invEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1101) (e Q.E-c1100)) (h Q.F-t11010)) ,
    tt

  decode : Code Y → M.Cells
  decode d = (vertices d , edges d) , chambers d

  vertices-eta : (w : M.Cells) → vertices (encode w) ≡ fst (fst w)
  vertices-eta ((v , e) , h) i Q.V-v01 = v Q.V-v01
  vertices-eta ((v , e) , h) i Q.V-v11 = v Q.V-v11
  vertices-eta ((v , e) , h) i Q.V-v21 = v Q.V-v21
  vertices-eta ((v , e) , h) i Q.V-e001 = v Q.V-e001
  vertices-eta ((v , e) , h) i Q.V-e010 = v Q.V-e010
  vertices-eta ((v , e) , h) i Q.V-e011 = v Q.V-e011
  vertices-eta ((v , e) , h) i Q.V-e101 = v Q.V-e101
  vertices-eta ((v , e) , h) i Q.V-e110 = v Q.V-e110
  vertices-eta ((v , e) , h) i Q.V-e111 = v Q.V-e111
  vertices-eta ((v , e) , h) i Q.V-e201 = v Q.V-e201
  vertices-eta ((v , e) , h) i Q.V-e210 = v Q.V-e210
  vertices-eta ((v , e) , h) i Q.V-e211 = v Q.V-e211
  vertices-eta ((v , e) , h) i Q.V-f100 = v Q.V-f100
  vertices-eta ((v , e) , h) i Q.V-f010 = v Q.V-f010
  vertices-eta ((v , e) , h) i Q.V-f110 = v Q.V-f110
  vertices-eta ((v , e) , h) i Q.V-f001 = v Q.V-f001
  vertices-eta ((v , e) , h) i Q.V-f101 = v Q.V-f101
  vertices-eta ((v , e) , h) i Q.V-f011 = v Q.V-f011
  vertices-eta ((v , e) , h) i Q.V-f111 = v Q.V-f111

  edges-eta : (w : M.Cells) → PathP (λ i → (e : Q.Edge) → vertices-eta w i (Q.source e) ≡ vertices-eta w i (Q.target e)) (edges (encode w)) (snd (fst w))
  edges-eta ((v , e) , h) i Q.E-a0012 = e Q.E-a0012
  edges-eta ((v , e) , h) i Q.E-a0101 = e Q.E-a0101
  edges-eta ((v , e) , h) i Q.E-a0111 = e Q.E-a0111
  edges-eta ((v , e) , h) i Q.E-a0112 = e Q.E-a0112
  edges-eta ((v , e) , h) i Q.E-a1012 = e Q.E-a1012
  edges-eta ((v , e) , h) i Q.E-a1100 = e Q.E-a1100
  edges-eta ((v , e) , h) i Q.E-a1110 = e Q.E-a1110
  edges-eta ((v , e) , h) i Q.E-a1112 = e Q.E-a1112
  edges-eta ((v , e) , h) i Q.E-a2011 = e Q.E-a2011
  edges-eta ((v , e) , h) i Q.E-a2100 = e Q.E-a2100
  edges-eta ((v , e) , h) i Q.E-a2110 = e Q.E-a2110
  edges-eta ((v , e) , h) i Q.E-a2111 = e Q.E-a2111
  edges-eta ((v , e) , h) i Q.E-c1000 = e Q.E-c1000
  edges-eta ((v , e) , h) i Q.E-b1001 = e Q.E-b1001
  edges-eta ((v , e) , h) i Q.E-b1002 = e Q.E-b1002
  edges-eta ((v , e) , h) i Q.E-b0100 = e Q.E-b0100
  edges-eta ((v , e) , h) i Q.E-c0101 = e Q.E-c0101
  edges-eta ((v , e) , h) i Q.E-b0102 = e Q.E-b0102
  edges-eta ((v , e) , h) i Q.E-b1100 = e Q.E-b1100
  edges-eta ((v , e) , h) i Q.E-c1100 = e Q.E-c1100
  edges-eta ((v , e) , h) i Q.E-b1101 = e Q.E-b1101
  edges-eta ((v , e) , h) i Q.E-c1101 = e Q.E-c1101
  edges-eta ((v , e) , h) i Q.E-b1102 = e Q.E-b1102
  edges-eta ((v , e) , h) i Q.E-b0010 = e Q.E-b0010
  edges-eta ((v , e) , h) i Q.E-b0011 = e Q.E-b0011
  edges-eta ((v , e) , h) i Q.E-c0012 = e Q.E-c0012
  edges-eta ((v , e) , h) i Q.E-b1010 = e Q.E-b1010
  edges-eta ((v , e) , h) i Q.E-c1010 = e Q.E-c1010
  edges-eta ((v , e) , h) i Q.E-b1011 = e Q.E-b1011
  edges-eta ((v , e) , h) i Q.E-b1012 = e Q.E-b1012
  edges-eta ((v , e) , h) i Q.E-c1012 = e Q.E-c1012
  edges-eta ((v , e) , h) i Q.E-b0110 = e Q.E-b0110
  edges-eta ((v , e) , h) i Q.E-b0111 = e Q.E-b0111
  edges-eta ((v , e) , h) i Q.E-c0111 = e Q.E-c0111
  edges-eta ((v , e) , h) i Q.E-b0112 = e Q.E-b0112
  edges-eta ((v , e) , h) i Q.E-c0112 = e Q.E-c0112
  edges-eta ((v , e) , h) i Q.E-b1110 = e Q.E-b1110
  edges-eta ((v , e) , h) i Q.E-c1110 = e Q.E-c1110
  edges-eta ((v , e) , h) i Q.E-b1111 = e Q.E-b1111
  edges-eta ((v , e) , h) i Q.E-c1111 = e Q.E-c1111
  edges-eta ((v , e) , h) i Q.E-b1112 = e Q.E-b1112
  edges-eta ((v , e) , h) i Q.E-c1112 = e Q.E-c1112

  chambers-eta : (w : M.Cells) → PathP (λ i → (t : Q.Triangle) → M.Word (vertices-eta w i , edges-eta w i) t ≡ refl) (chambers (encode w)) (snd w)
  chambers-eta ((v , e) , h) i Q.F-t10010 = secEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1001) (e Q.E-c1000)) (h Q.F-t10010) i
  chambers-eta ((v , e) , h) i Q.F-t10020 = secEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1002) (e Q.E-c1000)) (h Q.F-t10020) i
  chambers-eta ((v , e) , h) i Q.F-t01001 = secEq (triangle-square-equiv (e Q.E-a0101) (e Q.E-b0100) (e Q.E-c0101)) (h Q.F-t01001) i
  chambers-eta ((v , e) , h) i Q.F-t01021 = secEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0102) (e Q.E-c0101)) (h Q.F-t01021) i
  chambers-eta ((v , e) , h) i Q.F-t11001 = secEq (triangle-square-equiv (e Q.E-a0101) (e Q.E-b1100) (e Q.E-c1101)) (h Q.F-t11001) i
  chambers-eta ((v , e) , h) i Q.F-t11010 = secEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1101) (e Q.E-c1100)) (h Q.F-t11010) i
  chambers-eta ((v , e) , h) i Q.F-t11020 = secEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1102) (e Q.E-c1100)) (h Q.F-t11020) i
  chambers-eta ((v , e) , h) i Q.F-t11021 = secEq (triangle-square-equiv (e Q.E-a2111) (e Q.E-b1102) (e Q.E-c1101)) (h Q.F-t11021) i
  chambers-eta ((v , e) , h) i Q.F-t00102 = secEq (triangle-square-equiv (e Q.E-a0012) (e Q.E-b0010) (e Q.E-c0012)) (h Q.F-t00102) i
  chambers-eta ((v , e) , h) i Q.F-t00112 = secEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0011) (e Q.E-c0012)) (h Q.F-t00112) i
  chambers-eta ((v , e) , h) i Q.F-t10102 = secEq (triangle-square-equiv (e Q.E-a0012) (e Q.E-b1010) (e Q.E-c1012)) (h Q.F-t10102) i
  chambers-eta ((v , e) , h) i Q.F-t10110 = secEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1011) (e Q.E-c1010)) (h Q.F-t10110) i
  chambers-eta ((v , e) , h) i Q.F-t10112 = secEq (triangle-square-equiv (e Q.E-a1112) (e Q.E-b1011) (e Q.E-c1012)) (h Q.F-t10112) i
  chambers-eta ((v , e) , h) i Q.F-t10120 = secEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1012) (e Q.E-c1010)) (h Q.F-t10120) i
  chambers-eta ((v , e) , h) i Q.F-t01101 = secEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b0110) (e Q.E-c0111)) (h Q.F-t01101) i
  chambers-eta ((v , e) , h) i Q.F-t01102 = secEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b0110) (e Q.E-c0112)) (h Q.F-t01102) i
  chambers-eta ((v , e) , h) i Q.F-t01112 = secEq (triangle-square-equiv (e Q.E-a1012) (e Q.E-b0111) (e Q.E-c0112)) (h Q.F-t01112) i
  chambers-eta ((v , e) , h) i Q.F-t01121 = secEq (triangle-square-equiv (e Q.E-a2011) (e Q.E-b0112) (e Q.E-c0111)) (h Q.F-t01121) i
  chambers-eta ((v , e) , h) i Q.F-t11101 = secEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b1110) (e Q.E-c1111)) (h Q.F-t11101) i
  chambers-eta ((v , e) , h) i Q.F-t11102 = secEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b1110) (e Q.E-c1112)) (h Q.F-t11102) i
  chambers-eta ((v , e) , h) i Q.F-t11110 = secEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1111) (e Q.E-c1110)) (h Q.F-t11110) i
  chambers-eta ((v , e) , h) i Q.F-t11112 = secEq (triangle-square-equiv (e Q.E-a1112) (e Q.E-b1111) (e Q.E-c1112)) (h Q.F-t11112) i
  chambers-eta ((v , e) , h) i Q.F-t11120 = secEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1112) (e Q.E-c1110)) (h Q.F-t11120) i
  chambers-eta ((v , e) , h) i Q.F-t11121 = secEq (triangle-square-equiv (e Q.E-a2111) (e Q.E-b1112) (e Q.E-c1111)) (h Q.F-t11121) i

  code-Iso : Iso M.Cells (Code Y)
  code-Iso .Iso.fun = encode
  code-Iso .Iso.inv = decode
  code-Iso .Iso.sec (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xv21 , pa1112) , (xe001 , pa0012) , (xe011 , pa0112) , (xv11 , pa0111) , (xe010 , pa0101) , (xe101 , pa1012) , (xe201 , pa2011) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pc0101 , qt01001) , (pb0102 , qt01021) , (pc1101 , qt11001) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc1012 , qt10102) , (pb1011 , qt10112) , (pc1010 , qt10110) , (pb1012 , qt10120) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pb0111 , qt01112) , (pb0112 , qt01121) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , (pb1102 , qt11021) , (pc1100 , qt11020) , (pb1101 , qt11010) , tt) i =
    xv01 ,
    (xe110 , pa1100) ,
    (xe111 , pa1110) ,
    (xv21 , pa1112) ,
    (xe001 , pa0012) ,
    (xe011 , pa0112) ,
    (xv11 , pa0111) ,
    (xe010 , pa0101) ,
    (xe101 , pa1012) ,
    (xe201 , pa2011) ,
    (xe210 , pa2100) ,
    (xe211 , pa2110) ,
    (xf100 , pc1000) ,
    (xf010 , pb0100) ,
    (xf110 , pb1100) ,
    (xf001 , pb0010) ,
    (xf101 , pb1010) ,
    (xf011 , pb0110) ,
    (xf111 , pb1110) ,
    (pb1001 , retEq (triangle-square-equiv pa1100 pb1001 pc1000) qt10010 i) ,
    (pb1002 , retEq (triangle-square-equiv pa2100 pb1002 pc1000) qt10020 i) ,
    (pc0101 , retEq (triangle-square-equiv pa0101 pb0100 pc0101) qt01001 i) ,
    (pb0102 , retEq (triangle-square-equiv pa2011 pb0102 pc0101) qt01021 i) ,
    (pc1101 , retEq (triangle-square-equiv pa0101 pb1100 pc1101) qt11001 i) ,
    (pc0012 , retEq (triangle-square-equiv pa0012 pb0010 pc0012) qt00102 i) ,
    (pb0011 , retEq (triangle-square-equiv pa1012 pb0011 pc0012) qt00112 i) ,
    (pc1012 , retEq (triangle-square-equiv pa0012 pb1010 pc1012) qt10102 i) ,
    (pb1011 , retEq (triangle-square-equiv pa1112 pb1011 pc1012) qt10112 i) ,
    (pc1010 , retEq (triangle-square-equiv pa1110 pb1011 pc1010) qt10110 i) ,
    (pb1012 , retEq (triangle-square-equiv pa2100 pb1012 pc1010) qt10120 i) ,
    (pc0111 , retEq (triangle-square-equiv pa0111 pb0110 pc0111) qt01101 i) ,
    (pc0112 , retEq (triangle-square-equiv pa0112 pb0110 pc0112) qt01102 i) ,
    (pb0111 , retEq (triangle-square-equiv pa1012 pb0111 pc0112) qt01112 i) ,
    (pb0112 , retEq (triangle-square-equiv pa2011 pb0112 pc0111) qt01121 i) ,
    (pc1111 , retEq (triangle-square-equiv pa0111 pb1110 pc1111) qt11101 i) ,
    (pc1112 , retEq (triangle-square-equiv pa0112 pb1110 pc1112) qt11102 i) ,
    (pb1111 , retEq (triangle-square-equiv pa1112 pb1111 pc1112) qt11112 i) ,
    (pc1110 , retEq (triangle-square-equiv pa1110 pb1111 pc1110) qt11110 i) ,
    (pb1112 , retEq (triangle-square-equiv pa2110 pb1112 pc1110) qt11120 i) ,
    (pa2111 , retEq (triangle-square-equiv pa2111 pb1112 pc1111) qt11121 i) ,
    (pb1102 , retEq (triangle-square-equiv pa2111 pb1102 pc1101) qt11021 i) ,
    (pc1100 , retEq (triangle-square-equiv pa2110 pb1102 pc1100) qt11020 i) ,
    (pb1101 , retEq (triangle-square-equiv pa1100 pb1101 pc1100) qt11010 i) ,
    tt
  code-Iso .Iso.ret w i = (vertices-eta w i , edges-eta w i) , chambers-eta w i

  abstract
    maps-code-equiv : (Q.Cap → Y) ≃ Code Y
    maps-code-equiv = compEquiv M.cells-equiv (isoToEquiv code-Iso)

    maps-code-vertex : (h : Q.Cap → Y) → fst (fst maps-code-equiv h) ≡ h Q.root
    maps-code-vertex h = refl
