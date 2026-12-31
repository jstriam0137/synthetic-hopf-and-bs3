{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeBase where

-- The suspended projective monomial A³B. We retain a pointed map,
-- as the pullback of a fibre equation needs a representative.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import SuspendedProjectiveClass using (K)
import SphereReductionDomain
import SuspendedUniversalClass

module I = SphereReductionDomain.At 1
B : Pointed₀
B = (typ I.Z × typ I.Z) , (pt I.Z , pt I.Z)
module L = SuspendedUniversalClass.From B
P = L.U 43

cube : I.Z →∙ K 6
cube = (λ x → mul 2 4 (fst I.s x) (mul 2 2 (fst I.s x) (fst I.s x)))
  , (cong (λ t → mul 2 4 t (mul 2 2 (fst I.s (pt I.Z)) (fst I.s (pt I.Z)))) (snd I.s)
    ∙ mul-zero-left 2 4 _)

u : B →∙ K 8
u = (λ { (x , y) → mul 6 2 (fst cube x) (fst I.s y) })
  , (cong (λ t → mul 6 2 t (fst I.s (pt I.Z))) (snd cube) ∙ mul-zero-left 6 2 _)

module Suspension where
  w : (k : ℕ) → L.U k →∙ K (k + 8)
  w zero = u
  w (suc k) = cup-suspend (k + 8) (w k)

  abstract
    agrees : (k : ℕ) → ∣ w k ∣₂ ≡ fst (L.rise k 8) ∣ u ∣₂
    agrees zero = refl
    agrees (suc k) = cup-suspension-standard (k + 8) ∣ w k ∣₂
      ∙ cong (fst (L.S.up k 8 {A = L.U k})) (agrees k)

open Suspension using (w; agrees)

abstract
  a : P →∙ K 51
  a = w 43

  formula : a ≡ w 43
  formula = refl

  value : ∣ a ∣₂ ≡ fst (L.up 43 8) ∣ u ∣₂
  value = agrees 43 ∙ L.agrees 43 8 ∣ u ∣₂

b : P →∙ K 55
b = Sq⁺∙ 51 4 ∘∙ a
