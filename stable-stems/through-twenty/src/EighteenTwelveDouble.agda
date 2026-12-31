{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveDouble where

-- Twice the Hopf generator is realized by a multiple of W₁₂σ₂₃.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StablePrecomposition using (module StableRight)
open import StemSeven.Cyclic120 using (module Chart)
import TwelfthTen
open TwelfthTen.Division using (module Exchange)
open import CyclicKernelMultiple using (module Image)
open import ThirteenColumns using () renaming (module W₁₁ to Eleven; module W₁₂ to Twelve)
import HopfKernel.Brunerie as Whitehead
import NineKernel
import SquareOrder
import TwelveHopf
open import JamesInvariant using (module James; module With)
open ST using (∣_∣₂)

module Critical = James 9 19 (9 , refl) (8 , refl)
module J = James 9 26 (2 , refl) (1 , refl)
module Byσ = With 9 19 (9 , refl) (8 , refl) (σ 11) (2 , refl) (1 , refl) using (natural)
module D₁₂ = NineKernel.James.Degree 10 28 using (E; killed)
module C = Chart 239 J.Z (seventh-stem 12)
A₁₂ = J.Y
A₁₃ = π'Gr 30 (S₊∙ 13)
E₁₁ = J.E
E₁₂ = D₁₂.E
H₁₂ = J.H
wσ : fst A₁₂
wσ = ∣ Twelve.W.w ∘∙ σ 14 ∣₂
twice-σ : fst J.Z
twice-σ = pos 2 ℤ[ J.Z ]· C.generator

private
  module W = Whitehead.Critical 10
  id₂₁ = ∣ idfun∙ (S₊∙ 21) ∣₂
  twice-id = pos 2 ℤ[ Critical.Z ]· id₂₁
  by-σ₂₁ = StableRight.precompose 7 12 (σ 12) (S₊∙ 21)

  opaque
    -- Exactness gives a class over twice the identity. Subtract
    -- a suspension with the same suspension, using the eleventh stem.
    -- The result is a multiple of the critical Whitehead square.
    twice-identity : Image.Multiple Critical.Z (fst Critical.H W.square) twice-id
    twice-identity = Image.generate W.E Critical.H W.square W.kernel→multiple
      (Exchange.cover W.E Critical.H Critical.E TwelveHopf.double Critical.suspends) twice-id
      (Critical.exact-P twice-id (homPresℤ· Critical.P id₂₁ (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 20 (S₊∙ 11) ]·_) (cong ∣_∣₂ (∘∙-idˡ Eleven.W.w))
        ∙ SquareOrder.OddSquare.On.twice 8 50 refl))

    apply-σ : fst by-σ₂₁ twice-id ≡ twice-σ
    apply-σ = homPresℤ· by-σ₂₁ id₂₁ (pos 2) ∙ cong (pos 2 ℤ[ J.Z ]·_)
      (cong ∣_∣₂ (∘∙-idʳ (σ 12)) ∙ sym (seventh-stem-at-one 12))

opaque
  killed : isInKer E₁₂ wσ
  killed = D₁₂.killed ∣ σ 14 ∣₂

  twice : Image.Multiple J.Z (fst H₁₂ wσ) twice-σ
  twice = Image.map by-σ₂₁ (fst Critical.H W.square) twice-id
    (fst H₁₂ wσ) twice-σ (Byσ.natural W.square) apply-σ twice-identity
