{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DegreeMagnitude where

-- Turn the absolute degree of a sphere map into the corresponding
-- statement about its pointed homotopy class, allowing either sign.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (abs)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Degree using (degree)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
open import CellObstruction using (Degree)
import JoinDegree
import SphereWeight

abstract
  sign : (n : ℕ) (v : S₊∙ (suc n) →∙ S₊∙ (suc n)) →
      abs (degree (suc n) (fst v)) ≡ 2 → Degree n v 2
  sign n v d = let k , e = πₙ'Sⁿ-gen-by-idfun n ST.∣ v ∣₂ in
      k , (cong abs (sym (JoinDegree.pointed n v ∙ SphereWeight.At.coordinate n
        (SphereWeight.At.coord n) (πₙ'Sⁿ≅ℤ-idfun∙ n) ST.∣ v ∣₂ k e)) ∙ d) , e
