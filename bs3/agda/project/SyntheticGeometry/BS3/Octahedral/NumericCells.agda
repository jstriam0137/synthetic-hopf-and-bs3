{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericCells where

-- Generated, source-bound collapse certificate.  The chosen missing
-- chamber is retained as a whole 2-cell throughout normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.S2.Base as Sphere
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (S²≃SuspS¹)
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Octahedral.NumericFlags

private
  variable
    ℓ : Level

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
  Square pa0001 pc0001 refl pb0000

encode : {Y : Type ℓ} → (NumericFlags → Y) → Code Y
encode f =
  f v00 ,
  (f e100 , (λ i → f (a1000 i))) ,
  (f v20 , (λ i → f (a1002 i))) ,
  (f e000 , (λ i → f (a0002 i))) ,
  (f v10 , (λ i → f (a0001 i))) ,
  (f e001 , (λ i → f (a0011 i))) ,
  (f v21 , (λ i → f (a0012 i))) ,
  (f e010 , (λ i → f (a0102 i))) ,
  (f v11 , (λ i → f (a0101 i))) ,
  (f e011 , (λ i → f (a0111 i))) ,
  (f e101 , (λ i → f (a1010 i))) ,
  (f e110 , (λ i → f (a1102 i))) ,
  (f v01 , (λ i → f (a1100 i))) ,
  (f e111 , (λ i → f (a1110 i))) ,
  (f e200 , (λ i → f (a2000 i))) ,
  (f e201 , (λ i → f (a2010 i))) ,
  (f e210 , (λ i → f (a2100 i))) ,
  (f e211 , (λ i → f (a2110 i))) ,
  (f f000 , (λ i → f (b0000 i))) ,
  (f f100 , (λ i → f (b1000 i))) ,
  (f f010 , (λ i → f (b0100 i))) ,
  (f f110 , (λ i → f (b1100 i))) ,
  (f f001 , (λ i → f (b0010 i))) ,
  (f f101 , (λ i → f (b1010 i))) ,
  (f f011 , (λ i → f (b0110 i))) ,
  (f f111 , (λ i → f (b1110 i))) ,
  ((λ i → f (c0102 i)) , (λ i j → f (t01002 i j))) ,
  ((λ i → f (b0101 i)) , (λ i j → f (t01012 i j))) ,
  ((λ i → f (c0100 i)) , (λ i j → f (t01010 i j))) ,
  ((λ i → f (b0102 i)) , (λ i j → f (t01020 i j))) ,
  ((λ i → f (c0101 i)) , (λ i j → f (t01001 i j))) ,
  ((λ i → f (a2011 i)) , (λ i j → f (t01021 i j))) ,
  ((λ i → f (c0111 i)) , (λ i j → f (t01101 i j))) ,
  ((λ i → f (b0112 i)) , (λ i j → f (t01121 i j))) ,
  ((λ i → f (c0110 i)) , (λ i j → f (t01120 i j))) ,
  ((λ i → f (b0111 i)) , (λ i j → f (t01110 i j))) ,
  ((λ i → f (c1002 i)) , (λ i j → f (t10002 i j))) ,
  ((λ i → f (b1001 i)) , (λ i j → f (t10012 i j))) ,
  ((λ i → f (c1000 i)) , (λ i j → f (t10010 i j))) ,
  ((λ i → f (b1002 i)) , (λ i j → f (t10020 i j))) ,
  ((λ i → f (c1001 i)) , (λ i j → f (t10001 i j))) ,
  ((λ i → f (a2101 i)) , (λ i j → f (t10021 i j))) ,
  ((λ i → f (c1011 i)) , (λ i j → f (t10101 i j))) ,
  ((λ i → f (b1012 i)) , (λ i j → f (t10121 i j))) ,
  ((λ i → f (c1010 i)) , (λ i j → f (t10120 i j))) ,
  ((λ i → f (b1011 i)) , (λ i j → f (t10110 i j))) ,
  ((λ i → f (c1012 i)) , (λ i j → f (t10102 i j))) ,
  ((λ i → f (a1112 i)) , (λ i j → f (t10112 i j))) ,
  ((λ i → f (c1102 i)) , (λ i j → f (t11002 i j))) ,
  ((λ i → f (b1101 i)) , (λ i j → f (t11012 i j))) ,
  ((λ i → f (c1100 i)) , (λ i j → f (t11010 i j))) ,
  ((λ i → f (b1102 i)) , (λ i j → f (t11020 i j))) ,
  ((λ i → f (c1101 i)) , (λ i j → f (t11001 i j))) ,
  ((λ i → f (a2111 i)) , (λ i j → f (t11021 i j))) ,
  ((λ i → f (c1111 i)) , (λ i j → f (t11101 i j))) ,
  ((λ i → f (b1112 i)) , (λ i j → f (t11121 i j))) ,
  ((λ i → f (c1110 i)) , (λ i j → f (t11120 i j))) ,
  ((λ i → f (b1111 i)) , (λ i j → f (t11110 i j))) ,
  ((λ i → f (c1112 i)) , (λ i j → f (t11112 i j))) ,
  ((λ i → f (a0112 i)) , (λ i j → f (t11102 i j))) ,
  ((λ i → f (c0112 i)) , (λ i j → f (t01102 i j))) ,
  ((λ i → f (a1012 i)) , (λ i j → f (t01112 i j))) ,
  ((λ i → f (c0012 i)) , (λ i j → f (t00102 i j))) ,
  ((λ i → f (b0011 i)) , (λ i j → f (t00112 i j))) ,
  ((λ i → f (c0010 i)) , (λ i j → f (t00110 i j))) ,
  ((λ i → f (b0012 i)) , (λ i j → f (t00120 i j))) ,
  ((λ i → f (c0011 i)) , (λ i j → f (t00101 i j))) ,
  ((λ i → f (a2001 i)) , (λ i j → f (t00121 i j))) ,
  ((λ i → f (c0002 i)) , (λ i j → f (t00002 i j))) ,
  ((λ i → f (b0001 i)) , (λ i j → f (t00012 i j))) ,
  ((λ i → f (c0000 i)) , (λ i j → f (t00010 i j))) ,
  ((λ i → f (b0002 i)) , (λ i j → f (t00020 i j))) ,
  ((λ i → f (c0001 i)) , (λ i j → f (t00021 i j))) ,
  (λ i j → f (t00001 i j))

decode : {Y : Type ℓ} → Code Y → NumericFlags → Y
decode (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe110 , pa1102) , (xv01 , pa1100) , (xe111 , pa1110) , (xe200 , pa2000) , (xe201 , pa2010) , (xe210 , pa2100) , (xe211 , pa2110) , (xf000 , pb0000) , (xf100 , pb1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pc0101 , qt01001) , (pa2011 , qt01021) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc1002 , qt10002) , (pb1001 , qt10012) , (pc1000 , qt10010) , (pb1002 , qt10020) , (pc1001 , qt10001) , (pa2101 , qt10021) , (pc1011 , qt10101) , (pb1012 , qt10121) , (pc1010 , qt10120) , (pb1011 , qt10110) , (pc1012 , qt10102) , (pa1112 , qt10112) , (pc1102 , qt11002) , (pb1101 , qt11012) , (pc1100 , qt11010) , (pb1102 , qt11020) , (pc1101 , qt11001) , (pa2111 , qt11021) , (pc1111 , qt11101) , (pb1112 , qt11121) , (pc1110 , qt11120) , (pb1111 , qt11110) , (pc1112 , qt11112) , (pa0112 , qt11102) , (pc0112 , qt01102) , (pa1012 , qt01112) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc0010 , qt00110) , (pb0012 , qt00120) , (pc0011 , qt00101) , (pa2001 , qt00121) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pc0001 , qt00021) , qt00001) = λ
  { v00 → xv00
  ; v01 → xv01
  ; v10 → xv10
  ; v11 → xv11
  ; v20 → xv20
  ; v21 → xv21
  ; e000 → xe000
  ; e001 → xe001
  ; e010 → xe010
  ; e011 → xe011
  ; e100 → xe100
  ; e101 → xe101
  ; e110 → xe110
  ; e111 → xe111
  ; e200 → xe200
  ; e201 → xe201
  ; e210 → xe210
  ; e211 → xe211
  ; f000 → xf000
  ; f100 → xf100
  ; f010 → xf010
  ; f110 → xf110
  ; f001 → xf001
  ; f101 → xf101
  ; f011 → xf011
  ; f111 → xf111
  ; (a0001 i) → pa0001 i
  ; (a0002 i) → pa0002 i
  ; (a0011 i) → pa0011 i
  ; (a0012 i) → pa0012 i
  ; (a0101 i) → pa0101 i
  ; (a0102 i) → pa0102 i
  ; (a0111 i) → pa0111 i
  ; (a0112 i) → pa0112 i
  ; (a1000 i) → pa1000 i
  ; (a1002 i) → pa1002 i
  ; (a1010 i) → pa1010 i
  ; (a1012 i) → pa1012 i
  ; (a1100 i) → pa1100 i
  ; (a1102 i) → pa1102 i
  ; (a1110 i) → pa1110 i
  ; (a1112 i) → pa1112 i
  ; (a2000 i) → pa2000 i
  ; (a2001 i) → pa2001 i
  ; (a2010 i) → pa2010 i
  ; (a2011 i) → pa2011 i
  ; (a2100 i) → pa2100 i
  ; (a2101 i) → pa2101 i
  ; (a2110 i) → pa2110 i
  ; (a2111 i) → pa2111 i
  ; (b0000 i) → pb0000 i
  ; (c0000 i) → pc0000 i
  ; (b0001 i) → pb0001 i
  ; (c0001 i) → pc0001 i
  ; (b0002 i) → pb0002 i
  ; (c0002 i) → pc0002 i
  ; (b1000 i) → pb1000 i
  ; (c1000 i) → pc1000 i
  ; (b1001 i) → pb1001 i
  ; (c1001 i) → pc1001 i
  ; (b1002 i) → pb1002 i
  ; (c1002 i) → pc1002 i
  ; (b0100 i) → pb0100 i
  ; (c0100 i) → pc0100 i
  ; (b0101 i) → pb0101 i
  ; (c0101 i) → pc0101 i
  ; (b0102 i) → pb0102 i
  ; (c0102 i) → pc0102 i
  ; (b1100 i) → pb1100 i
  ; (c1100 i) → pc1100 i
  ; (b1101 i) → pb1101 i
  ; (c1101 i) → pc1101 i
  ; (b1102 i) → pb1102 i
  ; (c1102 i) → pc1102 i
  ; (b0010 i) → pb0010 i
  ; (c0010 i) → pc0010 i
  ; (b0011 i) → pb0011 i
  ; (c0011 i) → pc0011 i
  ; (b0012 i) → pb0012 i
  ; (c0012 i) → pc0012 i
  ; (b1010 i) → pb1010 i
  ; (c1010 i) → pc1010 i
  ; (b1011 i) → pb1011 i
  ; (c1011 i) → pc1011 i
  ; (b1012 i) → pb1012 i
  ; (c1012 i) → pc1012 i
  ; (b0110 i) → pb0110 i
  ; (c0110 i) → pc0110 i
  ; (b0111 i) → pb0111 i
  ; (c0111 i) → pc0111 i
  ; (b0112 i) → pb0112 i
  ; (c0112 i) → pc0112 i
  ; (b1110 i) → pb1110 i
  ; (c1110 i) → pc1110 i
  ; (b1111 i) → pb1111 i
  ; (c1111 i) → pc1111 i
  ; (b1112 i) → pb1112 i
  ; (c1112 i) → pc1112 i
  ; (t00001 i j) → qt00001 i j
  ; (t00002 i j) → qt00002 i j
  ; (t00010 i j) → qt00010 i j
  ; (t00012 i j) → qt00012 i j
  ; (t00020 i j) → qt00020 i j
  ; (t00021 i j) → qt00021 i j
  ; (t10001 i j) → qt10001 i j
  ; (t10002 i j) → qt10002 i j
  ; (t10010 i j) → qt10010 i j
  ; (t10012 i j) → qt10012 i j
  ; (t10020 i j) → qt10020 i j
  ; (t10021 i j) → qt10021 i j
  ; (t01001 i j) → qt01001 i j
  ; (t01002 i j) → qt01002 i j
  ; (t01010 i j) → qt01010 i j
  ; (t01012 i j) → qt01012 i j
  ; (t01020 i j) → qt01020 i j
  ; (t01021 i j) → qt01021 i j
  ; (t11001 i j) → qt11001 i j
  ; (t11002 i j) → qt11002 i j
  ; (t11010 i j) → qt11010 i j
  ; (t11012 i j) → qt11012 i j
  ; (t11020 i j) → qt11020 i j
  ; (t11021 i j) → qt11021 i j
  ; (t00101 i j) → qt00101 i j
  ; (t00102 i j) → qt00102 i j
  ; (t00110 i j) → qt00110 i j
  ; (t00112 i j) → qt00112 i j
  ; (t00120 i j) → qt00120 i j
  ; (t00121 i j) → qt00121 i j
  ; (t10101 i j) → qt10101 i j
  ; (t10102 i j) → qt10102 i j
  ; (t10110 i j) → qt10110 i j
  ; (t10112 i j) → qt10112 i j
  ; (t10120 i j) → qt10120 i j
  ; (t10121 i j) → qt10121 i j
  ; (t01101 i j) → qt01101 i j
  ; (t01102 i j) → qt01102 i j
  ; (t01110 i j) → qt01110 i j
  ; (t01112 i j) → qt01112 i j
  ; (t01120 i j) → qt01120 i j
  ; (t01121 i j) → qt01121 i j
  ; (t11101 i j) → qt11101 i j
  ; (t11102 i j) → qt11102 i j
  ; (t11110 i j) → qt11110 i j
  ; (t11112 i j) → qt11112 i j
  ; (t11120 i j) → qt11120 i j
  ; (t11121 i j) → qt11121 i j
  }

encode-decode : {Y : Type ℓ} (d : Code Y) → encode (decode d) ≡ d
encode-decode (xv00 , (xe100 , pa1000) , (xv20 , pa1002) , (xe000 , pa0002) , (xv10 , pa0001) , (xe001 , pa0011) , (xv21 , pa0012) , (xe010 , pa0102) , (xv11 , pa0101) , (xe011 , pa0111) , (xe101 , pa1010) , (xe110 , pa1102) , (xv01 , pa1100) , (xe111 , pa1110) , (xe200 , pa2000) , (xe201 , pa2010) , (xe210 , pa2100) , (xe211 , pa2110) , (xf000 , pb0000) , (xf100 , pb1000) , (xf010 , pb0100) , (xf110 , pb1100) , (xf001 , pb0010) , (xf101 , pb1010) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0102 , qt01002) , (pb0101 , qt01012) , (pc0100 , qt01010) , (pb0102 , qt01020) , (pc0101 , qt01001) , (pa2011 , qt01021) , (pc0111 , qt01101) , (pb0112 , qt01121) , (pc0110 , qt01120) , (pb0111 , qt01110) , (pc1002 , qt10002) , (pb1001 , qt10012) , (pc1000 , qt10010) , (pb1002 , qt10020) , (pc1001 , qt10001) , (pa2101 , qt10021) , (pc1011 , qt10101) , (pb1012 , qt10121) , (pc1010 , qt10120) , (pb1011 , qt10110) , (pc1012 , qt10102) , (pa1112 , qt10112) , (pc1102 , qt11002) , (pb1101 , qt11012) , (pc1100 , qt11010) , (pb1102 , qt11020) , (pc1101 , qt11001) , (pa2111 , qt11021) , (pc1111 , qt11101) , (pb1112 , qt11121) , (pc1110 , qt11120) , (pb1111 , qt11110) , (pc1112 , qt11112) , (pa0112 , qt11102) , (pc0112 , qt01102) , (pa1012 , qt01112) , (pc0012 , qt00102) , (pb0011 , qt00112) , (pc0010 , qt00110) , (pb0012 , qt00120) , (pc0011 , qt00101) , (pa2001 , qt00121) , (pc0002 , qt00002) , (pb0001 , qt00012) , (pc0000 , qt00010) , (pb0002 , qt00020) , (pc0001 , qt00021) , qt00001) = refl

decode-encode : {Y : Type ℓ} (f : NumericFlags → Y) → decode (encode f) ≡ f
decode-encode f = funExt λ
  { v00 → refl
  ; v01 → refl
  ; v10 → refl
  ; v11 → refl
  ; v20 → refl
  ; v21 → refl
  ; e000 → refl
  ; e001 → refl
  ; e010 → refl
  ; e011 → refl
  ; e100 → refl
  ; e101 → refl
  ; e110 → refl
  ; e111 → refl
  ; e200 → refl
  ; e201 → refl
  ; e210 → refl
  ; e211 → refl
  ; f000 → refl
  ; f100 → refl
  ; f010 → refl
  ; f110 → refl
  ; f001 → refl
  ; f101 → refl
  ; f011 → refl
  ; f111 → refl
  ; (a0001 i) → refl
  ; (a0002 i) → refl
  ; (a0011 i) → refl
  ; (a0012 i) → refl
  ; (a0101 i) → refl
  ; (a0102 i) → refl
  ; (a0111 i) → refl
  ; (a0112 i) → refl
  ; (a1000 i) → refl
  ; (a1002 i) → refl
  ; (a1010 i) → refl
  ; (a1012 i) → refl
  ; (a1100 i) → refl
  ; (a1102 i) → refl
  ; (a1110 i) → refl
  ; (a1112 i) → refl
  ; (a2000 i) → refl
  ; (a2001 i) → refl
  ; (a2010 i) → refl
  ; (a2011 i) → refl
  ; (a2100 i) → refl
  ; (a2101 i) → refl
  ; (a2110 i) → refl
  ; (a2111 i) → refl
  ; (b0000 i) → refl
  ; (c0000 i) → refl
  ; (b0001 i) → refl
  ; (c0001 i) → refl
  ; (b0002 i) → refl
  ; (c0002 i) → refl
  ; (b1000 i) → refl
  ; (c1000 i) → refl
  ; (b1001 i) → refl
  ; (c1001 i) → refl
  ; (b1002 i) → refl
  ; (c1002 i) → refl
  ; (b0100 i) → refl
  ; (c0100 i) → refl
  ; (b0101 i) → refl
  ; (c0101 i) → refl
  ; (b0102 i) → refl
  ; (c0102 i) → refl
  ; (b1100 i) → refl
  ; (c1100 i) → refl
  ; (b1101 i) → refl
  ; (c1101 i) → refl
  ; (b1102 i) → refl
  ; (c1102 i) → refl
  ; (b0010 i) → refl
  ; (c0010 i) → refl
  ; (b0011 i) → refl
  ; (c0011 i) → refl
  ; (b0012 i) → refl
  ; (c0012 i) → refl
  ; (b1010 i) → refl
  ; (c1010 i) → refl
  ; (b1011 i) → refl
  ; (c1011 i) → refl
  ; (b1012 i) → refl
  ; (c1012 i) → refl
  ; (b0110 i) → refl
  ; (c0110 i) → refl
  ; (b0111 i) → refl
  ; (c0111 i) → refl
  ; (b0112 i) → refl
  ; (c0112 i) → refl
  ; (b1110 i) → refl
  ; (c1110 i) → refl
  ; (b1111 i) → refl
  ; (c1111 i) → refl
  ; (b1112 i) → refl
  ; (c1112 i) → refl
  ; (t00001 i j) → refl
  ; (t00002 i j) → refl
  ; (t00010 i j) → refl
  ; (t00012 i j) → refl
  ; (t00020 i j) → refl
  ; (t00021 i j) → refl
  ; (t10001 i j) → refl
  ; (t10002 i j) → refl
  ; (t10010 i j) → refl
  ; (t10012 i j) → refl
  ; (t10020 i j) → refl
  ; (t10021 i j) → refl
  ; (t01001 i j) → refl
  ; (t01002 i j) → refl
  ; (t01010 i j) → refl
  ; (t01012 i j) → refl
  ; (t01020 i j) → refl
  ; (t01021 i j) → refl
  ; (t11001 i j) → refl
  ; (t11002 i j) → refl
  ; (t11010 i j) → refl
  ; (t11012 i j) → refl
  ; (t11020 i j) → refl
  ; (t11021 i j) → refl
  ; (t00101 i j) → refl
  ; (t00102 i j) → refl
  ; (t00110 i j) → refl
  ; (t00112 i j) → refl
  ; (t00120 i j) → refl
  ; (t00121 i j) → refl
  ; (t10101 i j) → refl
  ; (t10102 i j) → refl
  ; (t10110 i j) → refl
  ; (t10112 i j) → refl
  ; (t10120 i j) → refl
  ; (t10121 i j) → refl
  ; (t01101 i j) → refl
  ; (t01102 i j) → refl
  ; (t01110 i j) → refl
  ; (t01112 i j) → refl
  ; (t01120 i j) → refl
  ; (t01121 i j) → refl
  ; (t11101 i j) → refl
  ; (t11102 i j) → refl
  ; (t11110 i j) → refl
  ; (t11112 i j) → refl
  ; (t11120 i j) → refl
  ; (t11121 i j) → refl
  }

maps-code-Iso : (Y : Type ℓ) → Iso (NumericFlags → Y) (Code Y)
maps-code-Iso Y = iso encode decode encode-decode decode-encode

