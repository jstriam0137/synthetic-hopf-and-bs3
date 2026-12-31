{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRimDouble where

-- The suspension kernel on S¹⁸ already realizes twice the generator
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
import SeventeenCritical
open import JamesInvariant using (module James; module With)
open ST using (∣_∣₂)

module Critical = James 15 31 (15 , refl) (14 , refl)
module J = James 15 34 (12 , refl) (11 , refl)
module Byν = With 15 31 (15 , refl) (14 , refl) (ν 27) (12 , refl) (11 , refl) using (natural)
module D₁₈ = NineKernel.James.Degree 16 36
module C = Chart 23 J.Z (third-stem 28)
A₁₈ = J.Y
A₁₉ = π'Gr 38 (S₊∙ 19)
E₁₇ = J.E
E₁₈ = D₁₈.E
H₁₈ = J.H
wν : fst A₁₈
wν = ∣ Whitehead.Critical.w 16 ∘∙ ν 30 ∣₂
twice-ν : fst J.Z
twice-ν = pos 2 ℤ[ J.Z ]· C.generator

private
  module W = Whitehead.Critical 16
  id₃₃ = ∣ idfun∙ (S₊∙ 33) ∣₂
  twice-id = pos 2 ℤ[ Critical.Z ]· id₃₃
  by-ν₃₃ = StableRight.precompose 3 28 (ν 28) (S₊∙ 33)

  opaque
    -- Exactness gives a class over twice the identity. Subtract
    -- a suspension with the same suspension, using the seventeenth stem.
    -- The result is a multiple of the critical Whitehead square.
    twice-identity : Image.Multiple Critical.Z (fst Critical.H W.square) twice-id
    twice-identity = Image.generate W.E Critical.H W.square W.kernel→multiple
      (Exchange.cover W.E Critical.H Critical.E SeventeenCritical.double Critical.suspends) twice-id
      (Critical.exact-P twice-id (homPresℤ· Critical.P id₃₃ (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 32 (S₊∙ 17) ]·_) (cong ∣_∣₂ (∘∙-idˡ (Whitehead.Critical.w 15)))
        ∙ SquareOrder.OddSquare.On.twice 14 128 refl))

    apply-ν : fst by-ν₃₃ twice-id ≡ twice-ν
    apply-ν = homPresℤ· by-ν₃₃ id₃₃ (pos 2) ∙ cong (pos 2 ℤ[ J.Z ]·_)
      (cong ∣_∣₂ (∘∙-idʳ (ν 28)) ∙ sym (third-stem-at-one 28))

opaque
  killed : isInKer E₁₈ wν
  killed = D₁₈.killed ∣ ν 30 ∣₂

  twice : Image.Multiple J.Z (fst H₁₈ wν) twice-ν
  twice = Image.map by-ν₃₃ (fst Critical.H W.square) twice-id
    (fst H₁₈ wν) twice-ν (Byν.natural W.square) apply-ν twice-identity
