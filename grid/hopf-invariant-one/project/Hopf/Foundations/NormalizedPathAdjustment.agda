{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedPathAdjustment where

-- Adjust only the starting normalization of a path of normalized maps.
-- The underlying map at every interval point stays literally unchanged.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)

private
  variable
    ℓX ℓS ℓB : Level

adjustStart : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  {unit : X → S} {constant : X → B} {f : S → B}
  {a b : (x : X) → constant x ≡ f (unit x)}
  (normal : a ≡ b) {target : NormalizedMap unit constant} →
  (f , b) ≡ target → (f , a) ≡ target
adjustStart normal {target = target} path i = fst (path i) ,
  λ x → hcomp
    (λ j → λ { (i = i0) → normal (~ j) x
               ; (i = i1) → snd target x })
    (snd (path i) x)

adjustStartMap : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  {unit : X → S} {constant : X → B} {f : S → B}
  {a b : (x : X) → constant x ≡ f (unit x)}
  (normal : a ≡ b) {target : NormalizedMap unit constant}
  (path : (f , b) ≡ target) →
  cong fst (adjustStart normal path) ≡ cong fst path
adjustStartMap normal path = refl
