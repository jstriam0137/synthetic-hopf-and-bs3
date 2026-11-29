{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.CornerPlus.Cells where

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
import SyntheticGeometry.BS3.Octahedral.StarCaps.CornerPlus.Presentation as Q

private
  variable ℓ : Level

Code : (Y : Type ℓ) → Type ℓ
Code Y =
  Σ[ xv01 ∈ Y ]
  Σ[ za1100 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe110 = fst za1100; pa1100 = snd za1100 in
  Σ[ za1110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe111 = fst za1110; pa1110 = snd za1110 in
  Σ[ za2100 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe210 = fst za2100; pa2100 = snd za2100 in
  Σ[ za2110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe211 = fst za2110; pa2110 = snd za2110 in
  Σ[ zc1000 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xf100 = fst zc1000; pc1000 = snd zc1000 in
  Σ[ zc1100 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xf110 = fst zc1100; pc1100 = snd zc1100 in
  Σ[ zc1010 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xf101 = fst zc1010; pc1010 = snd zc1010 in
  Σ[ zc1110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xf111 = fst zc1110; pc1110 = snd zc1110 in
  Σ[ zb1001 ∈ LastPair pa1100 pc1000 ]
  let pb1001 = fst zb1001; qt10010 = snd zb1001 in
  Σ[ zb1002 ∈ LastPair pa2100 pc1000 ]
  let pb1002 = fst zb1002; qt10020 = snd zb1002 in
  Σ[ zb1101 ∈ LastPair pa1100 pc1100 ]
  let pb1101 = fst zb1101; qt11010 = snd zb1101 in
  Σ[ zb1102 ∈ LastPair pa2110 pc1100 ]
  let pb1102 = fst zb1102; qt11020 = snd zb1102 in
  Σ[ zb1011 ∈ LastPair pa1110 pc1010 ]
  let pb1011 = fst zb1011; qt10110 = snd zb1011 in
  Σ[ zb1012 ∈ LastPair pa2100 pc1010 ]
  let pb1012 = fst zb1012; qt10120 = snd zb1012 in
  Σ[ zb1111 ∈ LastPair pa1110 pc1110 ]
  let pb1111 = fst zb1111; qt11110 = snd zb1111 in
  Σ[ zb1112 ∈ LastPair pa2110 pc1110 ]
  let pb1112 = fst zb1112; qt11120 = snd zb1112 in
  Unit

module Maps {ℓ : Level} (Y : Type ℓ) where
  module M = MappingOut Q.presentation Y

  vertices : Code Y → Q.Vertex → Y
  vertices (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf110 , pc1100) , (xf101 , pc1010) , (xf111 , pc1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pb1101 , qt11010) , (pb1102 , qt11020) , (pb1011 , qt10110) , (pb1012 , qt10120) , (pb1111 , qt11110) , (pb1112 , qt11120) , tt) = λ
    { Q.V-v01 → xv01
    ; Q.V-e110 → xe110
    ; Q.V-e111 → xe111
    ; Q.V-e210 → xe210
    ; Q.V-e211 → xe211
    ; Q.V-f100 → xf100
    ; Q.V-f110 → xf110
    ; Q.V-f101 → xf101
    ; Q.V-f111 → xf111
    }

  edges : (d : Code Y) (e : Q.Edge) → vertices d (Q.source e) ≡ vertices d (Q.target e)
  edges (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf110 , pc1100) , (xf101 , pc1010) , (xf111 , pc1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pb1101 , qt11010) , (pb1102 , qt11020) , (pb1011 , qt10110) , (pb1012 , qt10120) , (pb1111 , qt11110) , (pb1112 , qt11120) , tt) = λ
    { Q.E-a1100 → pa1100
    ; Q.E-a1110 → pa1110
    ; Q.E-a2100 → pa2100
    ; Q.E-a2110 → pa2110
    ; Q.E-c1000 → pc1000
    ; Q.E-b1001 → pb1001
    ; Q.E-b1002 → pb1002
    ; Q.E-c1100 → pc1100
    ; Q.E-b1101 → pb1101
    ; Q.E-b1102 → pb1102
    ; Q.E-c1010 → pc1010
    ; Q.E-b1011 → pb1011
    ; Q.E-b1012 → pb1012
    ; Q.E-c1110 → pc1110
    ; Q.E-b1111 → pb1111
    ; Q.E-b1112 → pb1112
    }

  chambers : (d : Code Y) (t : Q.Triangle) → M.Word (vertices d , edges d) t ≡ refl
  chambers (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf110 , pc1100) , (xf101 , pc1010) , (xf111 , pc1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pb1101 , qt11010) , (pb1102 , qt11020) , (pb1011 , qt10110) , (pb1012 , qt10120) , (pb1111 , qt11110) , (pb1112 , qt11120) , tt) = λ
    { Q.F-t10010 → fst (triangle-square-equiv pa1100 pb1001 pc1000) qt10010
    ; Q.F-t10020 → fst (triangle-square-equiv pa2100 pb1002 pc1000) qt10020
    ; Q.F-t11010 → fst (triangle-square-equiv pa1100 pb1101 pc1100) qt11010
    ; Q.F-t11020 → fst (triangle-square-equiv pa2110 pb1102 pc1100) qt11020
    ; Q.F-t10110 → fst (triangle-square-equiv pa1110 pb1011 pc1010) qt10110
    ; Q.F-t10120 → fst (triangle-square-equiv pa2100 pb1012 pc1010) qt10120
    ; Q.F-t11110 → fst (triangle-square-equiv pa1110 pb1111 pc1110) qt11110
    ; Q.F-t11120 → fst (triangle-square-equiv pa2110 pb1112 pc1110) qt11120
    }

  encode : M.Cells → Code Y
  encode ((v , e) , h) =
    v Q.V-v01 ,
    (v Q.V-e110 , e Q.E-a1100) ,
    (v Q.V-e111 , e Q.E-a1110) ,
    (v Q.V-e210 , e Q.E-a2100) ,
    (v Q.V-e211 , e Q.E-a2110) ,
    (v Q.V-f100 , e Q.E-c1000) ,
    (v Q.V-f110 , e Q.E-c1100) ,
    (v Q.V-f101 , e Q.E-c1010) ,
    (v Q.V-f111 , e Q.E-c1110) ,
    (e Q.E-b1001 , invEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1001) (e Q.E-c1000)) (h Q.F-t10010)) ,
    (e Q.E-b1002 , invEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1002) (e Q.E-c1000)) (h Q.F-t10020)) ,
    (e Q.E-b1101 , invEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1101) (e Q.E-c1100)) (h Q.F-t11010)) ,
    (e Q.E-b1102 , invEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1102) (e Q.E-c1100)) (h Q.F-t11020)) ,
    (e Q.E-b1011 , invEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1011) (e Q.E-c1010)) (h Q.F-t10110)) ,
    (e Q.E-b1012 , invEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1012) (e Q.E-c1010)) (h Q.F-t10120)) ,
    (e Q.E-b1111 , invEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1111) (e Q.E-c1110)) (h Q.F-t11110)) ,
    (e Q.E-b1112 , invEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1112) (e Q.E-c1110)) (h Q.F-t11120)) ,
    tt

  decode : Code Y → M.Cells
  decode d = (vertices d , edges d) , chambers d

  vertices-eta : (w : M.Cells) → vertices (encode w) ≡ fst (fst w)
  vertices-eta ((v , e) , h) i Q.V-v01 = v Q.V-v01
  vertices-eta ((v , e) , h) i Q.V-e110 = v Q.V-e110
  vertices-eta ((v , e) , h) i Q.V-e111 = v Q.V-e111
  vertices-eta ((v , e) , h) i Q.V-e210 = v Q.V-e210
  vertices-eta ((v , e) , h) i Q.V-e211 = v Q.V-e211
  vertices-eta ((v , e) , h) i Q.V-f100 = v Q.V-f100
  vertices-eta ((v , e) , h) i Q.V-f110 = v Q.V-f110
  vertices-eta ((v , e) , h) i Q.V-f101 = v Q.V-f101
  vertices-eta ((v , e) , h) i Q.V-f111 = v Q.V-f111

  edges-eta : (w : M.Cells) → PathP (λ i → (e : Q.Edge) → vertices-eta w i (Q.source e) ≡ vertices-eta w i (Q.target e)) (edges (encode w)) (snd (fst w))
  edges-eta ((v , e) , h) i Q.E-a1100 = e Q.E-a1100
  edges-eta ((v , e) , h) i Q.E-a1110 = e Q.E-a1110
  edges-eta ((v , e) , h) i Q.E-a2100 = e Q.E-a2100
  edges-eta ((v , e) , h) i Q.E-a2110 = e Q.E-a2110
  edges-eta ((v , e) , h) i Q.E-c1000 = e Q.E-c1000
  edges-eta ((v , e) , h) i Q.E-b1001 = e Q.E-b1001
  edges-eta ((v , e) , h) i Q.E-b1002 = e Q.E-b1002
  edges-eta ((v , e) , h) i Q.E-c1100 = e Q.E-c1100
  edges-eta ((v , e) , h) i Q.E-b1101 = e Q.E-b1101
  edges-eta ((v , e) , h) i Q.E-b1102 = e Q.E-b1102
  edges-eta ((v , e) , h) i Q.E-c1010 = e Q.E-c1010
  edges-eta ((v , e) , h) i Q.E-b1011 = e Q.E-b1011
  edges-eta ((v , e) , h) i Q.E-b1012 = e Q.E-b1012
  edges-eta ((v , e) , h) i Q.E-c1110 = e Q.E-c1110
  edges-eta ((v , e) , h) i Q.E-b1111 = e Q.E-b1111
  edges-eta ((v , e) , h) i Q.E-b1112 = e Q.E-b1112

  chambers-eta : (w : M.Cells) → PathP (λ i → (t : Q.Triangle) → M.Word (vertices-eta w i , edges-eta w i) t ≡ refl) (chambers (encode w)) (snd w)
  chambers-eta ((v , e) , h) i Q.F-t10010 = secEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1001) (e Q.E-c1000)) (h Q.F-t10010) i
  chambers-eta ((v , e) , h) i Q.F-t10020 = secEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1002) (e Q.E-c1000)) (h Q.F-t10020) i
  chambers-eta ((v , e) , h) i Q.F-t11010 = secEq (triangle-square-equiv (e Q.E-a1100) (e Q.E-b1101) (e Q.E-c1100)) (h Q.F-t11010) i
  chambers-eta ((v , e) , h) i Q.F-t11020 = secEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1102) (e Q.E-c1100)) (h Q.F-t11020) i
  chambers-eta ((v , e) , h) i Q.F-t10110 = secEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1011) (e Q.E-c1010)) (h Q.F-t10110) i
  chambers-eta ((v , e) , h) i Q.F-t10120 = secEq (triangle-square-equiv (e Q.E-a2100) (e Q.E-b1012) (e Q.E-c1010)) (h Q.F-t10120) i
  chambers-eta ((v , e) , h) i Q.F-t11110 = secEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1111) (e Q.E-c1110)) (h Q.F-t11110) i
  chambers-eta ((v , e) , h) i Q.F-t11120 = secEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1112) (e Q.E-c1110)) (h Q.F-t11120) i

  code-Iso : Iso M.Cells (Code Y)
  code-Iso .Iso.fun = encode
  code-Iso .Iso.inv = decode
  code-Iso .Iso.sec (xv01 , (xe110 , pa1100) , (xe111 , pa1110) , (xe210 , pa2100) , (xe211 , pa2110) , (xf100 , pc1000) , (xf110 , pc1100) , (xf101 , pc1010) , (xf111 , pc1110) , (pb1001 , qt10010) , (pb1002 , qt10020) , (pb1101 , qt11010) , (pb1102 , qt11020) , (pb1011 , qt10110) , (pb1012 , qt10120) , (pb1111 , qt11110) , (pb1112 , qt11120) , tt) i =
    xv01 ,
    (xe110 , pa1100) ,
    (xe111 , pa1110) ,
    (xe210 , pa2100) ,
    (xe211 , pa2110) ,
    (xf100 , pc1000) ,
    (xf110 , pc1100) ,
    (xf101 , pc1010) ,
    (xf111 , pc1110) ,
    (pb1001 , retEq (triangle-square-equiv pa1100 pb1001 pc1000) qt10010 i) ,
    (pb1002 , retEq (triangle-square-equiv pa2100 pb1002 pc1000) qt10020 i) ,
    (pb1101 , retEq (triangle-square-equiv pa1100 pb1101 pc1100) qt11010 i) ,
    (pb1102 , retEq (triangle-square-equiv pa2110 pb1102 pc1100) qt11020 i) ,
    (pb1011 , retEq (triangle-square-equiv pa1110 pb1011 pc1010) qt10110 i) ,
    (pb1012 , retEq (triangle-square-equiv pa2100 pb1012 pc1010) qt10120 i) ,
    (pb1111 , retEq (triangle-square-equiv pa1110 pb1111 pc1110) qt11110 i) ,
    (pb1112 , retEq (triangle-square-equiv pa2110 pb1112 pc1110) qt11120 i) ,
    tt
  code-Iso .Iso.ret w i = (vertices-eta w i , edges-eta w i) , chambers-eta w i

  abstract
    maps-code-equiv : (Q.Cap → Y) ≃ Code Y
    maps-code-equiv = compEquiv M.cells-equiv (isoToEquiv code-Iso)

    maps-code-vertex : (h : Q.Cap → Y) → fst (fst maps-code-equiv h) ≡ h Q.root
    maps-code-vertex h = refl
