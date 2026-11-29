{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.MiddlePlus.Cells where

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
import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddlePlus.Presentation as Q

private
  variable ℓ : Level

Code : (Y : Type ℓ) → Type ℓ
Code Y =
  Σ[ xv11 ∈ Y ]
  Σ[ za0111 ∈ (Σ[ x ∈ Y ] xv11 ≡ x) ]
  let xe011 = fst za0111; pa0111 = snd za0111 in
  Σ[ za0112 ∈ (Σ[ x ∈ Y ] x ≡ xe011) ]
  let xv21 = fst za0112; pa0112 = snd za0112 in
  Σ[ zb0110 ∈ (Σ[ x ∈ Y ] xe011 ≡ x) ]
  let xf011 = fst zb0110; pb0110 = snd zb0110 in
  Σ[ zb1110 ∈ (Σ[ x ∈ Y ] xe011 ≡ x) ]
  let xf111 = fst zb1110; pb1110 = snd zb1110 in
  Σ[ zc0111 ∈ LongPair pa0111 pb0110 ]
  let pc0111 = fst zc0111; qt01101 = snd zc0111 in
  Σ[ zc0112 ∈ LongPair pa0112 pb0110 ]
  let pc0112 = fst zc0112; qt01102 = snd zc0112 in
  Σ[ zc1111 ∈ LongPair pa0111 pb1110 ]
  let pc1111 = fst zc1111; qt11101 = snd zc1111 in
  Σ[ zc1112 ∈ LongPair pa0112 pb1110 ]
  let pc1112 = fst zc1112; qt11102 = snd zc1112 in
  Unit

module Maps {ℓ : Level} (Y : Type ℓ) where
  module M = MappingOut Q.presentation Y

  vertices : Code Y → Q.Vertex → Y
  vertices (xv11 , (xe011 , pa0111) , (xv21 , pa0112) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pc1111 , qt11101) , (pc1112 , qt11102) , tt) = λ
    { Q.V-v11 → xv11
    ; Q.V-v21 → xv21
    ; Q.V-e011 → xe011
    ; Q.V-f011 → xf011
    ; Q.V-f111 → xf111
    }

  edges : (d : Code Y) (e : Q.Edge) → vertices d (Q.source e) ≡ vertices d (Q.target e)
  edges (xv11 , (xe011 , pa0111) , (xv21 , pa0112) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pc1111 , qt11101) , (pc1112 , qt11102) , tt) = λ
    { Q.E-a0111 → pa0111
    ; Q.E-a0112 → pa0112
    ; Q.E-b0110 → pb0110
    ; Q.E-c0111 → pc0111
    ; Q.E-c0112 → pc0112
    ; Q.E-b1110 → pb1110
    ; Q.E-c1111 → pc1111
    ; Q.E-c1112 → pc1112
    }

  chambers : (d : Code Y) (t : Q.Triangle) → M.Word (vertices d , edges d) t ≡ refl
  chambers (xv11 , (xe011 , pa0111) , (xv21 , pa0112) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pc1111 , qt11101) , (pc1112 , qt11102) , tt) = λ
    { Q.F-t01101 → fst (triangle-square-equiv pa0111 pb0110 pc0111) qt01101
    ; Q.F-t01102 → fst (triangle-square-equiv pa0112 pb0110 pc0112) qt01102
    ; Q.F-t11101 → fst (triangle-square-equiv pa0111 pb1110 pc1111) qt11101
    ; Q.F-t11102 → fst (triangle-square-equiv pa0112 pb1110 pc1112) qt11102
    }

  encode : M.Cells → Code Y
  encode ((v , e) , h) =
    v Q.V-v11 ,
    (v Q.V-e011 , e Q.E-a0111) ,
    (v Q.V-v21 , e Q.E-a0112) ,
    (v Q.V-f011 , e Q.E-b0110) ,
    (v Q.V-f111 , e Q.E-b1110) ,
    (e Q.E-c0111 , invEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b0110) (e Q.E-c0111)) (h Q.F-t01101)) ,
    (e Q.E-c0112 , invEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b0110) (e Q.E-c0112)) (h Q.F-t01102)) ,
    (e Q.E-c1111 , invEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b1110) (e Q.E-c1111)) (h Q.F-t11101)) ,
    (e Q.E-c1112 , invEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b1110) (e Q.E-c1112)) (h Q.F-t11102)) ,
    tt

  decode : Code Y → M.Cells
  decode d = (vertices d , edges d) , chambers d

  vertices-eta : (w : M.Cells) → vertices (encode w) ≡ fst (fst w)
  vertices-eta ((v , e) , h) i Q.V-v11 = v Q.V-v11
  vertices-eta ((v , e) , h) i Q.V-v21 = v Q.V-v21
  vertices-eta ((v , e) , h) i Q.V-e011 = v Q.V-e011
  vertices-eta ((v , e) , h) i Q.V-f011 = v Q.V-f011
  vertices-eta ((v , e) , h) i Q.V-f111 = v Q.V-f111

  edges-eta : (w : M.Cells) → PathP (λ i → (e : Q.Edge) → vertices-eta w i (Q.source e) ≡ vertices-eta w i (Q.target e)) (edges (encode w)) (snd (fst w))
  edges-eta ((v , e) , h) i Q.E-a0111 = e Q.E-a0111
  edges-eta ((v , e) , h) i Q.E-a0112 = e Q.E-a0112
  edges-eta ((v , e) , h) i Q.E-b0110 = e Q.E-b0110
  edges-eta ((v , e) , h) i Q.E-c0111 = e Q.E-c0111
  edges-eta ((v , e) , h) i Q.E-c0112 = e Q.E-c0112
  edges-eta ((v , e) , h) i Q.E-b1110 = e Q.E-b1110
  edges-eta ((v , e) , h) i Q.E-c1111 = e Q.E-c1111
  edges-eta ((v , e) , h) i Q.E-c1112 = e Q.E-c1112

  chambers-eta : (w : M.Cells) → PathP (λ i → (t : Q.Triangle) → M.Word (vertices-eta w i , edges-eta w i) t ≡ refl) (chambers (encode w)) (snd w)
  chambers-eta ((v , e) , h) i Q.F-t01101 = secEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b0110) (e Q.E-c0111)) (h Q.F-t01101) i
  chambers-eta ((v , e) , h) i Q.F-t01102 = secEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b0110) (e Q.E-c0112)) (h Q.F-t01102) i
  chambers-eta ((v , e) , h) i Q.F-t11101 = secEq (triangle-square-equiv (e Q.E-a0111) (e Q.E-b1110) (e Q.E-c1111)) (h Q.F-t11101) i
  chambers-eta ((v , e) , h) i Q.F-t11102 = secEq (triangle-square-equiv (e Q.E-a0112) (e Q.E-b1110) (e Q.E-c1112)) (h Q.F-t11102) i

  code-Iso : Iso M.Cells (Code Y)
  code-Iso .Iso.fun = encode
  code-Iso .Iso.inv = decode
  code-Iso .Iso.sec (xv11 , (xe011 , pa0111) , (xv21 , pa0112) , (xf011 , pb0110) , (xf111 , pb1110) , (pc0111 , qt01101) , (pc0112 , qt01102) , (pc1111 , qt11101) , (pc1112 , qt11102) , tt) i =
    xv11 ,
    (xe011 , pa0111) ,
    (xv21 , pa0112) ,
    (xf011 , pb0110) ,
    (xf111 , pb1110) ,
    (pc0111 , retEq (triangle-square-equiv pa0111 pb0110 pc0111) qt01101 i) ,
    (pc0112 , retEq (triangle-square-equiv pa0112 pb0110 pc0112) qt01102 i) ,
    (pc1111 , retEq (triangle-square-equiv pa0111 pb1110 pc1111) qt11101 i) ,
    (pc1112 , retEq (triangle-square-equiv pa0112 pb1110 pc1112) qt11102 i) ,
    tt
  code-Iso .Iso.ret w i = (vertices-eta w i , edges-eta w i) , chambers-eta w i

  abstract
    maps-code-equiv : (Q.Cap → Y) ≃ Code Y
    maps-code-equiv = compEquiv M.cells-equiv (isoToEquiv code-Iso)

    maps-code-vertex : (h : Q.Cap → Y) → fst (fst maps-code-equiv h) ≡ h Q.root
    maps-code-vertex h = refl
