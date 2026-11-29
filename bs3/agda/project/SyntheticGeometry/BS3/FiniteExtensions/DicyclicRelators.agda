{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.DicyclicRelators where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P

module Quaternion where
  open GroupStr (S.Q16 .snd)
  path : (a b : S.Q16 .fst) → a .fst ≡ b .fst → a ≡ b
  path a b = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) {u = a} {v = b}
  abstract
    reverse : W.value S.Q16 P.axial P.edge-q W.axial-conjugate ≡ 1g
    reverse = path (W.value S.Q16 P.axial P.edge-q W.axial-conjugate) 1g refl
    half : W.value S.Q16 P.axial P.edge-q W.axial-fourth ≡ 1g
    half = path (W.value S.Q16 P.axial P.edge-q W.axial-fourth) 1g refl

module Diagonal where
  open C.Operations S.Dic3
  path : (a b : S.Dic3 .fst) → a .fst ≡ b .fst → a ≡ b
  path a b = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) {u = a} {v = b}
  abstract
    reverse : W.value S.Dic3 P.diagonal P.edge-d W.axial-conjugate ≡ 1g
    reverse = path (W.value S.Dic3 P.diagonal P.edge-d W.axial-conjugate) 1g refl
    half : (P.edge-d · P.edge-d) · inv (power P.diagonal 3) ≡ 1g
    half = path ((P.edge-d · P.edge-d) · inv (power P.diagonal 3)) 1g refl
