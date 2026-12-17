{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthStem where

-- Suspension and candidate constructions. The reductions below take
-- explicit hypotheses. TenthComplete assembles the unconditional result.
import TenthSuspensions as E
import TenthKernels as K
import OctonionicSquare as O
import MuProduct as M
import BetaOne as B
import TenthCriterion as C
import TenthDescent as D
import TenthImage as I
import NineSquareEta as N
import TenSquareEta as T
import ElevenComparison as L
import EleventhStemCandidate as X
import ElevenReversal as R
import ThreeImage as Low
import FiveImage as High
import NullHopf as Hopf
import HopfAction as Action
import TorsorDouble
import JoinInterchange
import TodaReversal
import TodaLifting
import SphereDual
import FourOverlap
import TenthMarks
import MarkedNullHopf
import TenthBounds
import ConeNuBar
import JamesBottom
import JamesBoundary

module Canonical where
  open TenthMarks public
module Images where
  open TenthBounds public
  module James where
    open JamesBottom public
    open JamesBoundary public using (covers; cover-modulo-boundary; estimate)
module Suspensions where
  open E public
module Descent where
  open D public
  open I public
module Nine where
  open N public
module Ten where
  open T public
module Eleven where
  open L public
  open R public using (common-member; identity; detects; canonical; module OnSphere; module OnSpectrum)
  module Reversal where
    open R public
module LowSpheres where
  module Three where
    open Low public
  module Five where
    open High public
module NullProducts where
  open Hopf public
  open MarkedNullHopf public using (full; opposite; opposite-at-two; kills-seventh; module Whitehead)
  module Geometry where
    open Action public
module Duality where
  open TodaReversal public
  module Lifting where
    open TodaLifting public
  module Spheres where
    open SphereDual public
module Kernels where
  open K public
module Octonionic where
  open O public
module Eta where
  open M public
module Beta where
  open B public
module Criterion where
  open C public

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)

-- Geometric criteria for the upper bound. The direct bound at nine
-- bypasses the order tests at eight.
module FromNine (small : Bound 48 (fst (E.A 9)))
  (nine : ¬ (K.K₉.u ≡ 1π' 19)) (ten : ¬ (K.K₁₀.u ≡ 1π' 20)) where

  upper : C.Upper
  upper = K.from-nine-bound nine ten 6 small
  module Marks = C.Bounded upper

  module ViaEleven (detect : ¬ (M.μη² ≡ 1π' 24)) (avoid : C.DetectBeta) where
    open Marks.Detected (Marks.via-eleven detect) avoid public
    null-hopf : Hopf.Full
    null-hopf = MarkedNullHopf.full

  module ViaFour (c : X.Candidate) (detect : ¬ (L.four c ≡ 1π' 24))
    (avoid : C.DetectBeta) = ViaEleven (λ p → detect (R.identity c ∙ p)) avoid

-- It is enough to count classes in the image of the double suspension.
module FromImage (small : ImageBound 24 (fst O.Tenth.double))
  (nine : ¬ (K.K₉.u ≡ 1π' 19)) (ten : ¬ (K.K₁₀.u ≡ 1π' 20)) =
  FromNine (O.Tenth.from-image 24 small) nine ten

private
  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import StableStems.ClassicalLow using (module H)
  open import SuspendedEtaChain using (η₃)
  open import SuspensionComposition using (raise)
  abstract
    align₅ : H.suspend η₃ 5 ≡ T.Hopf.eta 6
    align₅ = refl
    align₁₁ : H.suspend η₃ 11 ≡ T.Hopf.eta 12
    align₁₁ = cong (raise 8 7 6) align₅
    align₁₆ : H.suspend η₃ 16 ≡ T.Hopf.eta 17
    align₁₆ = cong (raise 14 13 5) align₁₁

abstract
  ten-mark : K.K₁₀.u ≡ T.wη
  ten-mark = K.mark-ten ∙ cong ∣_∣₂ (cong (E.Ten.J.W.w ∘∙_) align₁₆)

  ten-nonzero : ¬ T.AtTen.Example → ¬ (K.K₁₀.u ≡ 1π' 20)
  ten-nonzero no p = T.nonzero-if no (sym ten-mark ∙ p)

-- At S⁹ we ask for four values on the S⁴ side. The estimate
-- requiring just two values is imposed one suspension later.
module FromDescent (lo : ImageBound 4 (I.times-four 9)) (hi : ImageBound 3 (I.times-five 8))
  (extra : ¬ (O.Tenth.aη ≡ 1π' 17)) (no : ¬ T.AtTen.Example) =
  FromImage (I.twenty-four lo hi) (N.from-extra extra) (ten-nonzero no)

open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Data.Int.Base using (pos)
open import StemSeven.FourthStem using (q)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (fourteen-seven)
import QuaternionicImage as Q

-- A common sufficient condition for the two kernel identifications
-- and for removing the quaternionic coordinate of the lower image.
module FromProduct (odd : ImageBound 3 (I.times-five 8)) (opp : Hopf.OppositeAtTwo) where
  private module Top = Chart 119 Q.B fourteen-seven
  module At = Low.AtTen odd

  abstract
    primary-zero : Hopf.AtTwo
    primary-zero = Hopf.opposite-primary opp

    top-zero : isInKer At.four Low.qσ′
    top-zero = homPresℤ· E.E₉ (fst I.from-four Low.qσ′) (pos 9)
      ∙ multiply (E.A 10) (fst E.E₉ (fst I.from-four Low.qσ′)) 3 3
      ∙ cong (pos 3 ℤ[ E.A 10 ]·_) (Hopf.ReverseProduct.quaternionic 3 opp q Top.generator)
      ∙ rUnitℤ· (E.A 10) (pos 3)

  module Image = Low.Reduction odd top-zero
  module Whitehead = Hopf.Vanishing primary-zero

  module WithLift (c : Low.JamesLift.Choice) (kill : isInKer At.three (Low.JamesLift.ε′ c)) where
    small : ImageBound 24 (fst O.Tenth.double)
    small = I.twenty-four (Image.four c kill) odd

    module AtNine (nz : ¬ (pos 12 ℤ[ E.A 9 ]· Hopf.s₉ ≡ 1π' 19)) =
      FromImage small (Whitehead.Exact.nine-nonzero nz) (Whitehead.Exact.ten-nonzero nz)

    module FromSeven (extra : ¬ (O.Tenth.aη ≡ 1π' 17)) =
      AtNine (Hopf.from-extra extra)

module FromRotation (odd : ImageBound 3 (I.times-five 8)) (d : Hopf.EarlierRotation.Double) =
  FromProduct odd (Hopf.EarlierRotation.opposite d)
-- Only one detection at S⁹ is needed for both intervening kernels.
module WithImage (small : ImageBound 24 (fst O.Tenth.double))
  (nz : ¬ (pos 12 ℤ[ E.A 9 ]· Hopf.s₉ ≡ 1π' 19)) where
  private module W = MarkedNullHopf.Whitehead.Exact nz
  open FromImage small W.nine-nonzero W.ten-nonzero public

  module Detected (x : ¬ (TenthMarks.μη ≡ 1π' 22)) (y : ¬ (TenthMarks.β₁ ≡ 1π' 22)) where
    open TenthMarks.Detected.Bounded x y upper public

-- These estimates, periods and marks have no remaining premises.
module Proved where
  open MarkedNullHopf public using (full; opposite)
  open TenthBounds public using (period; odd)
  open TenthBounds.Through ConeNuBar.finish public
  open TenthMarks public using (μη; β₁; two; three; hom; stable; spectrum)

-- The last upper-bound test, followed by detection of the two marks.
module AtNine (nz : ¬ (pos 12 ℤ[ E.A 9 ]· Hopf.s₉ ≡ 1π' 19)) =
  WithImage Proved.image nz

module AtSeven (extra : ¬ (O.Tenth.aη ≡ 1π' 17)) = AtNine (Hopf.from-extra extra)
