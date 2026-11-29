{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.FacePlus.Cells where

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
import SyntheticGeometry.BS3.Octahedral.StarCaps.FacePlus.Presentation as Q

private
  variable ℓ : Level

Code : (Y : Type ℓ) → Type ℓ
Code Y =
  Σ[ xv01 ∈ Y ]
  Σ[ za1110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe111 = fst za1110; pa1110 = snd za1110 in
  Σ[ za1112 ∈ (Σ[ x ∈ Y ] x ≡ xe111) ]
  let xv21 = fst za1112; pa1112 = snd za1112 in
  Σ[ za0112 ∈ (Σ[ x ∈ Y ] xv21 ≡ x) ]
  let xe011 = fst za0112; pa0112 = snd za0112 in
  Σ[ za0111 ∈ (Σ[ x ∈ Y ] x ≡ xe011) ]
  let xv11 = fst za0111; pa0111 = snd za0111 in
  Σ[ za2110 ∈ (Σ[ x ∈ Y ] xv01 ≡ x) ]
  let xe211 = fst za2110; pa2110 = snd za2110 in
  Σ[ zb1110 ∈ (Σ[ x ∈ Y ] xe011 ≡ x) ]
  let xf111 = fst zb1110; pb1110 = snd zb1110 in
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
  Unit

module Maps {ℓ : Level} (Y : Type ℓ) where
  module M = MappingOut Q.presentation Y

  vertices : Code Y → Q.Vertex → Y
  vertices (xv01 , (xe111 , pa1110) , (xv21 , pa1112) , (xe011 , pa0112) , (xv11 , pa0111) , (xe211 , pa2110) , (xf111 , pb1110) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , tt) = λ
    { Q.V-v01 → xv01
    ; Q.V-v11 → xv11
    ; Q.V-v21 → xv21
    ; Q.V-e011 → xe011
    ; Q.V-e111 → xe111
    ; Q.V-e211 → xe211
    ; Q.V-f111 → xf111
    }

  edges : (d : Code Y) (e : Q.Edge) → vertices d (Q.source e) ≡ vertices d (Q.target e)
  edges (xv01 , (xe111 , pa1110) , (xv21 , pa1112) , (xe011 , pa0112) , (xv11 , pa0111) , (xe211 , pa2110) , (xf111 , pb1110) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , tt) = λ
    { Q.E-a0111 → pa0111
    ; Q.E-a0112 → pa0112
    ; Q.E-a1110 → pa1110
    ; Q.E-a1112 → pa1112
    ; Q.E-a2110 → pa2110
    ; Q.E-a2111 → pa2111
    ; Q.E-b1110 → pb1110
    ; Q.E-c1110 → pc1110
    ; Q.E-b1111 → pb1111
    ; Q.E-c1111 → pc1111
    ; Q.E-b1112 → pb1112
    ; Q.E-c1112 → pc1112
    }

  chambers : (d : Code Y) (t : Q.Triangle) → M.Word (vertices d , edges d) t ≡ refl
  chambers (xv01 , (xe111 , pa1110) , (xv21 , pa1112) , (xe011 , pa0112) , (xv11 , pa0111) , (xe211 , pa2110) , (xf111 , pb1110) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , tt) = λ
    { Q.F-t11101 → fst (triangle-square-equiv pa0111 pb1110 pc1111) qt11101
    ; Q.F-t11102 → fst (triangle-square-equiv pa0112 pb1110 pc1112) qt11102
    ; Q.F-t11110 → fst (triangle-square-equiv pa1110 pb1111 pc1110) qt11110
    ; Q.F-t11112 → fst (triangle-square-equiv pa1112 pb1111 pc1112) qt11112
    ; Q.F-t11120 → fst (triangle-square-equiv pa2110 pb1112 pc1110) qt11120
    ; Q.F-t11121 → fst (triangle-square-equiv pa2111 pb1112 pc1111) qt11121
    }

  encode : M.Cells → Code Y
  encode ((v , e) , h) =
    v Q.V-v01 ,
    (v Q.V-e111 , e Q.E-a1110) ,
    (v Q.V-v21 , e Q.E-a1112) ,
    (v Q.V-e011 , e Q.E-a0112) ,
    (v Q.V-v11 , e Q.E-a0111) ,
    (v Q.V-e211 , e Q.E-a2110) ,
    (v Q.V-f111 , e Q.E-b1110) ,
    (e Q.E-c1111 , invEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b1110) (e Q.E-c1111)) (h Q.F-t11101)) ,
    (e Q.E-c1112 , invEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b1110) (e Q.E-c1112)) (h Q.F-t11102)) ,
    (e Q.E-b1111 , invEq (triangle-square-equiv (e Q.E-a1112) (e Q.E-b1111) (e Q.E-c1112)) (h Q.F-t11112)) ,
    (e Q.E-c1110 , invEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1111) (e Q.E-c1110)) (h Q.F-t11110)) ,
    (e Q.E-b1112 , invEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1112) (e Q.E-c1110)) (h Q.F-t11120)) ,
    (e Q.E-a2111 , invEq (triangle-square-equiv (e Q.E-a2111) (e Q.E-b1112) (e Q.E-c1111)) (h Q.F-t11121)) ,
    tt

  decode : Code Y → M.Cells
  decode d = (vertices d , edges d) , chambers d

  vertices-eta : (w : M.Cells) → vertices (encode w) ≡ fst (fst w)
  vertices-eta ((v , e) , h) i Q.V-v01 = v Q.V-v01
  vertices-eta ((v , e) , h) i Q.V-v11 = v Q.V-v11
  vertices-eta ((v , e) , h) i Q.V-v21 = v Q.V-v21
  vertices-eta ((v , e) , h) i Q.V-e011 = v Q.V-e011
  vertices-eta ((v , e) , h) i Q.V-e111 = v Q.V-e111
  vertices-eta ((v , e) , h) i Q.V-e211 = v Q.V-e211
  vertices-eta ((v , e) , h) i Q.V-f111 = v Q.V-f111

  edges-eta : (w : M.Cells) → PathP (λ i → (e : Q.Edge) → vertices-eta w i (Q.source e) ≡ vertices-eta w i (Q.target e)) (edges (encode w)) (snd (fst w))
  edges-eta ((v , e) , h) i Q.E-a0111 = e Q.E-a0111
  edges-eta ((v , e) , h) i Q.E-a0112 = e Q.E-a0112
  edges-eta ((v , e) , h) i Q.E-a1110 = e Q.E-a1110
  edges-eta ((v , e) , h) i Q.E-a1112 = e Q.E-a1112
  edges-eta ((v , e) , h) i Q.E-a2110 = e Q.E-a2110
  edges-eta ((v , e) , h) i Q.E-a2111 = e Q.E-a2111
  edges-eta ((v , e) , h) i Q.E-b1110 = e Q.E-b1110
  edges-eta ((v , e) , h) i Q.E-c1110 = e Q.E-c1110
  edges-eta ((v , e) , h) i Q.E-b1111 = e Q.E-b1111
  edges-eta ((v , e) , h) i Q.E-c1111 = e Q.E-c1111
  edges-eta ((v , e) , h) i Q.E-b1112 = e Q.E-b1112
  edges-eta ((v , e) , h) i Q.E-c1112 = e Q.E-c1112

  chambers-eta : (w : M.Cells) → PathP (λ i → (t : Q.Triangle) → M.Word (vertices-eta w i , edges-eta w i) t ≡ refl) (chambers (encode w)) (snd w)
  chambers-eta ((v , e) , h) i Q.F-t11101 = secEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b1110) (e Q.E-c1111)) (h Q.F-t11101) i
  chambers-eta ((v , e) , h) i Q.F-t11102 = secEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b1110) (e Q.E-c1112)) (h Q.F-t11102) i
  chambers-eta ((v , e) , h) i Q.F-t11110 = secEq (triangle-square-equiv (e Q.E-a1110) (e Q.E-b1111) (e Q.E-c1110)) (h Q.F-t11110) i
  chambers-eta ((v , e) , h) i Q.F-t11112 = secEq (triangle-square-equiv (e Q.E-a1112) (e Q.E-b1111) (e Q.E-c1112)) (h Q.F-t11112) i
  chambers-eta ((v , e) , h) i Q.F-t11120 = secEq (triangle-square-equiv (e Q.E-a2110) (e Q.E-b1112) (e Q.E-c1110)) (h Q.F-t11120) i
  chambers-eta ((v , e) , h) i Q.F-t11121 = secEq (triangle-square-equiv (e Q.E-a2111) (e Q.E-b1112) (e Q.E-c1111)) (h Q.F-t11121) i

  code-Iso : Iso M.Cells (Code Y)
  code-Iso .Iso.fun = encode
  code-Iso .Iso.inv = decode
  code-Iso .Iso.sec (xv01 , (xe111 , pa1110) , (xv21 , pa1112) , (xe011 , pa0112) , (xv11 , pa0111) , (xe211 , pa2110) , (xf111 , pb1110) , (pc1111 , qt11101) , (pc1112 , qt11102) , (pb1111 , qt11112) , (pc1110 , qt11110) , (pb1112 , qt11120) , (pa2111 , qt11121) , tt) i =
    xv01 ,
    (xe111 , pa1110) ,
    (xv21 , pa1112) ,
    (xe011 , pa0112) ,
    (xv11 , pa0111) ,
    (xe211 , pa2110) ,
    (xf111 , pb1110) ,
    (pc1111 , retEq (triangle-square-equiv pa0111 pb1110 pc1111) qt11101 i) ,
    (pc1112 , retEq (triangle-square-equiv pa0112 pb1110 pc1112) qt11102 i) ,
    (pb1111 , retEq (triangle-square-equiv pa1112 pb1111 pc1112) qt11112 i) ,
    (pc1110 , retEq (triangle-square-equiv pa1110 pb1111 pc1110) qt11110 i) ,
    (pb1112 , retEq (triangle-square-equiv pa2110 pb1112 pc1110) qt11120 i) ,
    (pa2111 , retEq (triangle-square-equiv pa2111 pb1112 pc1111) qt11121 i) ,
    tt
  code-Iso .Iso.ret w i = (vertices-eta w i , edges-eta w i) , chambers-eta w i

  abstract
    maps-code-equiv : (Q.Cap → Y) ≃ Code Y
    maps-code-equiv = compEquiv M.cells-equiv (isoToEquiv code-Iso)

    maps-code-vertex : (h : Q.Cap → Y) → fst (fst maps-code-equiv h) ≡ h Q.root
    maps-code-vertex h = refl
