{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenTwelveHopf where

-- The full W₁₂σ column is monic. Its binary subgroup was
-- already detected one diagonal earlier, and the Hopf calculation
-- rules out an odd kernel. Thus H₁₂ descends to an epimorphism
-- on π₃₂(S¹³), where it vanishes on all double suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StemSeven.TorsionTransfer using (two)
open import EighteenTwelveDouble using (module C; module J; twice)
open import EighteenTwelveJoint using (P)
open import EighteenTwelveScalar using (vanishes)
open import EighteenBinaryBounds using (module Seventh)
open import EighteenOrders using (twelve-mono)
open import NineteenUpperSizes using (E₁₂; module Y)
open import NineteenElevenColumn using (E₁₁; module Eleven; H₁₂; onto)
import CyclicHopfPeriod
import JamesDifferential
open IsGroupHom

private
  module R = CyclicHopfPeriod.At 239 (seventh-stem 14) (seventh-stem 12)
    (π'-comm 28 {A = S₊∙ 23}) (π'-comm 26 {A = S₊∙ 21})
    idGroupHom P (compGroupHom P J.H) (λ x _ → T.∣ x , refl ∣₁)
  module K = R.Given (T.map (λ { (k , p) → k ,
    cong (k ℤ[ J.Z ]·_) (cong (fst J.H) (cong (fst P) (seventh-stem-at-one 14))) ∙ p }) twice)

abstract
  column : isInjective P
  column x p =
    let r = K.joint x p (cong (fst J.H) p ∙ pres1 (snd J.H))
        i , t = Seventh.cover x (Seventh.At.reduce (two 7) 1 x r)
    in sym t ∙ cong (fst Seventh.line) (twelve-mono i (cong (fst P) t ∙ p)) ∙ pres1 (snd Seventh.line)

  twelve : isSurjective E₁₂
  twelve = Y.InRange.onto (4 , refl) (3 , refl) column

module Read = JamesDifferential.Along.Onto E₁₂ H₁₂ vanishes twelve
hopf = Read.hom
double = compGroupHom E₁₁ E₁₂

abstract
  full : isSurjective hopf
  full y = T.map (λ { (x , p) → fst E₁₂ x , Read.triangle x ∙ p }) (onto y)

  earlier : (x : fst (Cubical.Homotopy.Group.Base.π'Gr 29 (S₊∙ 11))) → isInKer hopf (fst double x)
  earlier x = Read.triangle (fst E₁₁ x) ∙ Eleven.suspends x
