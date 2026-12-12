{-# OPTIONS --safe --cubical --guardedness #-}
module CayleyDicksonPlaneExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
import CayleyDicksonProjectiveCofiber as Plane
import CayleyDicksonPointedProjection as Hopf
import CofiberLoopPower

module Test = CofiberLoopPower.On 6 (S₊∙ 4) Hopf.projection-pointed

Extension : Type₁
Extension = Σ[ r ∈ (Plane.Q.HP 2 → typ (Ω (S₊∙ 5))) ]
  ((b : S₊ 4) → r (Plane.Q.inclusion 1 (Plane.line .fst b)) ≡ Test.power 8 .fst b)

private
  from-cofiber : Test.Extension 8 → Extension
  from-cofiber (r , bottom) = (λ z → r (invEq Plane.cofiber-to-plane z)) ,
    λ b → cong (λ z → r (invEq Plane.cofiber-to-plane z)) (sym (Plane.on-line b))
      ∙ cong r (retEq Plane.cofiber-to-plane (P.inr b)) ∙ bottom b

  to-cofiber : Extension → Test.Extension 8
  to-cofiber (r , bottom) = (λ z → r (Plane.cofiber-to-plane .fst z)) ,
    λ b → cong r (Plane.on-line b) ∙ bottom b

eight-zero→plane-extension : Test.Null 8 → PT.∥ Extension ∥₁
eight-zero→plane-extension z = PT.map from-cofiber (Test.null→extension 8 z)

plane-extension→eight-zero : PT.∥ Extension ∥₁ → Test.Null 8
plane-extension→eight-zero = PT.rec (ST.squash₂ _ _) (λ r → Test.extension→null 8 (to-cofiber r))
