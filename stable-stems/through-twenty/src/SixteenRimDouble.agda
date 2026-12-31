{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenRimDouble where

-- The suspension kernel on S¹⁴ already realizes twice the generator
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
import FourteenHopf
open import JamesInvariant using (module James; module With)
open ST using (∣_∣₂)

module Critical = James 11 23 (11 , refl) (10 , refl)
module J = James 11 26 (8 , refl) (7 , refl)
private module Byν = With 11 23 (11 , refl) (10 , refl) (ν 19) (8 , refl) (7 , refl)
module D₁₄ = NineKernel.James.Degree 12 28
module C = Chart 23 J.Z (third-stem 20)
A₁₄ = J.Y
A₁₅ = π'Gr 30 (S₊∙ 15)
E₁₃ = J.E
E₁₄ = D₁₄.E
H₁₄ = J.H
wν : fst A₁₄
wν = ∣ Whitehead.Critical.w 12 ∘∙ ν 22 ∣₂
twice-ν : fst J.Z
twice-ν = pos 2 ℤ[ J.Z ]· C.generator

private
  module W = Whitehead.Critical 12
  id₂₅ = ∣ idfun∙ (S₊∙ 25) ∣₂
  twice-id = pos 2 ℤ[ Critical.Z ]· id₂₅
  by-ν₂₅ = StableRight.precompose 3 20 (ν 20) (S₊∙ 25)

  opaque
    -- Exactness gives a class over twice the identity. Subtract
    -- a suspension with the same suspension, using the thirteenth stem.
    -- The result is a multiple of the critical Whitehead square.
    twice-identity : Image.Multiple Critical.Z (fst Critical.H W.square) twice-id
    twice-identity = Image.generate W.E Critical.H W.square W.kernel→multiple
      (Exchange.cover W.E Critical.H Critical.E FourteenHopf.double Critical.suspends) twice-id
      (Critical.exact-P twice-id (homPresℤ· Critical.P id₂₅ (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 24 (S₊∙ 13) ]·_) (cong ∣_∣₂ (∘∙-idˡ (Whitehead.Critical.w 11)))
        ∙ SquareOrder.OddSquare.On.twice 10 72 refl))

    apply-ν : fst by-ν₂₅ twice-id ≡ twice-ν
    apply-ν = homPresℤ· by-ν₂₅ id₂₅ (pos 2) ∙ cong (pos 2 ℤ[ J.Z ]·_)
      (cong ∣_∣₂ (∘∙-idʳ (ν 20)) ∙ sym (third-stem-at-one 20))

opaque
  killed : isInKer E₁₄ wν
  killed = D₁₄.killed ∣ ν 22 ∣₂

  twice : Image.Multiple J.Z (fst H₁₄ wν) twice-ν
  twice = Image.map by-ν₂₅ (fst Critical.H W.square) twice-id
    (fst H₁₄ wν) twice-ν (Byν.natural W.square) apply-ν twice-identity
