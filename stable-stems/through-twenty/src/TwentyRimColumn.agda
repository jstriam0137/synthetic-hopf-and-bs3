{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRimColumn where

-- The suspension kernel on S¹⁸ maps isomorphically to the even
-- multiples of ν under H₁₈. The only possible extra involution
-- vanishes since W₁₈η² = 0 and η²η = 12ν.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open import TwentyRimDouble
open import LowProducts using (η²·η; module η²η; module StableRight)
import NineteenEtaSquare as Previous
import EvenCyclicBoundary
import EvenHopfCorrection
open IsGroupHom

F = Stem.G 3 30
d = D₁₈.attaching
module U = Chart 23 F (third-stem 30)
c = π'-comm 36 {A = S₊∙ 18}
c′ = π'-comm 34 {A = S₊∙ 33}

private pre = StableRight.precompose 1 34 (η²η.right 30) (S₊∙ 18)

abstract
  mark : fst d U.generator ≡ wν
  mark = cong (fst d) (third-stem-at-one 30)

  kernel : (x : fst A₁₈) → isInKer E₁₈ x → isInIm d x
  kernel = D₁₈.preimage (14 , refl) (13 , refl)

  period : Period 12 A₁₈ wν
  period = cong (pos 12 ℤ[ A₁₈ ]·_) (sym mark) ∙ sym (homPresℤ· d U.generator (pos 12))
    ∙ cong (fst d) (cong (pos 12 ℤ[ F ]·_) (third-stem-at-one 30) ∙ sym (η²·η 30))
    ∙ cong ∣_∣₂ (sym (∘∙-assoc Previous.Column.J.W.w (η²η.left 30) (η²η.right 30)))
    ∙ cong (fst pre) (Previous.zero ∣ η²η.left 30 ∣₂) ∙ pres1 (snd pre)

module Boundary = EvenCyclicBoundary.At c c′ d E₁₈ H₁₈ 22 12 refl
  (third-stem 30) (third-stem 28) wν mark D₁₈.killed kernel twice
open Boundary.Given period public using (all; joint)

module P = EvenHopfCorrection.At c′ 23 11 (third-stem 28) refl using (module For)
open P.For E₁₈ H₁₈ wν killed twice public using (correct)
