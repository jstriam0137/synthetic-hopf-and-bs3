{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenRimDouble where

-- The suspension kernel on S¹⁶ already realizes twice the generator
-- of the Hopf target. Use the integral calculation before applying ν.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import LowProducts using (ν; module StableRight)
open import StemSeven.Cyclic120 using (module Chart)
import TwelfthTen
open TwelfthTen.Division using (module Exchange)
open import CyclicKernelMultiple using (module Image)
import HopfKernel.Brunerie as Whitehead
import NineKernel
import SquareOrder
import SixteenHopfParity
open import JamesInvariant using (module James; module With)
open ST using (∣_∣₂)

module Critical = James 13 27 (13 , refl) (12 , refl)
module J = James 13 30 (10 , refl) (9 , refl)
module Byν = With 13 27 (13 , refl) (12 , refl) (ν 23) (10 , refl) (9 , refl) using (natural)
module D₁₆ = NineKernel.James.Degree 14 32 using (E; killed)
module C = Chart 23 J.Z (third-stem 24)
A₁₆ = J.Y
A₁₇ = π'Gr 34 (S₊∙ 17)
E₁₅ = J.E
E₁₆ = D₁₆.E
H₁₆ = J.H
wν : fst A₁₆
wν = ∣ Whitehead.Critical.w 14 ∘∙ ν 26 ∣₂
twice-ν : fst J.Z
twice-ν = pos 2 ℤ[ J.Z ]· C.generator

private
  module W = Whitehead.Critical 14
  id₂₉ = ∣ idfun∙ (S₊∙ 29) ∣₂
  twice-id = pos 2 ℤ[ Critical.Z ]· id₂₉
  by-ν₂₉ = StableRight.precompose 3 24 (ν 24) (S₊∙ 29)

  opaque
    -- Exactness gives a class over twice the identity. Subtract
    -- a suspension with the same suspension, using the fifteenth stem.
    -- The result is a multiple of the critical Whitehead square.
    twice-identity : Image.Multiple Critical.Z (fst Critical.H W.square) twice-id
    twice-identity = Image.generate W.E Critical.H W.square W.kernel→multiple
      (Exchange.cover W.E Critical.H Critical.E SixteenHopfParity.double Critical.suspends) twice-id
      (Critical.exact-P twice-id (homPresℤ· Critical.P id₂₉ (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 28 (S₊∙ 15) ]·_) (cong ∣_∣₂ (∘∙-idˡ (Whitehead.Critical.w 13)))
        ∙ SquareOrder.OddSquare.On.twice 12 98 refl))

    apply-ν : fst by-ν₂₉ twice-id ≡ twice-ν
    apply-ν = homPresℤ· by-ν₂₉ id₂₉ (pos 2) ∙ cong (pos 2 ℤ[ J.Z ]·_)
      (cong ∣_∣₂ (∘∙-idʳ (ν 24)) ∙ sym (third-stem-at-one 24))

opaque
  killed : isInKer E₁₆ wν
  killed = D₁₆.killed ∣ ν 26 ∣₂

  twice : Image.Multiple J.Z (fst H₁₆ wν) twice-ν
  twice = Image.map by-ν₂₉ (fst Critical.H W.square) twice-id
    (fst H₁₆ wν) twice-ν (Byν.natural W.square) apply-ν twice-identity
