{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineBinaryChart where

-- The two cosets of the double suspension are represented by zero
-- and σ₉². Its eighth multiple is controlled by one value on S⁷.
open import Cubical.Foundations.Prelude hiding (transport)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenRestriction using (encode; u; letter; one)
open import FourteenthSixDescent using (A₇)
open import FourteenthOctonion using (module C)
open import FourteenthDescent using (A₉)
open import FourteenOctonionKernel using (E²; σ²₉; eighth; module X)
open import SevenBinaryBound using (Binary; include; exponent)
open import SevenBinaryChart using (Live; first; marked)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import FourteenthHopfAxis using (axis)
import JamesCupLift
import SevenBinaryBound
import FourteenOctonionKernel as K
import DeltaWhitehead
import OctonionicSquare as O
import OctonionicSplitting as Oct
import StemSeven.EtaPre as Pre
import StemSeven.NormalForm as Form
import StemSeven.Projection
import StemSeven.Client as Seven
import FourteenFifthBounds as F
import SevenThirdChart
import EightFourChart as L
import SixteenFourChart as S
open IsGroupHom

open import NineBinaryInput using (up; injective)
import NineBinaryInput

private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd A₉)
  module Cup = JamesCupLift.At 4
  module Top = SevenThirdChart.At F.nine
  module Data = NineBinaryInput.At exponent Top.killed
  comm = π'-comm 21 {A = S₊∙ 9}

abstract
  compare : pos 8 ℤ[ A₉ ]· σ²₉ ≡ fst up (pos 4 ℤ[ Binary ]· first)
  compare = eighth ∙ Data.fourth X.bottom ∙ cong (fst E²) (Data.correction ∙ multiply A₇ axis 4 3
    ∙ sym (homPresℤ· include first (pos 4)))

  small : Bound 64 (fst A₉)
  small = Data.small (T.rec (isPropBound _ _) (λ { (h , p) → SevenBinaryBound.At.bound h p })
      (Cup.extension encode one u letter))

private
  module At (m : L.Mark Binary first) where
    d = GroupEquiv→GroupHom (fst m)
    g = compGroupHom d up
    abstract
      mono : isMono g
      mono {x} {y} p = sym (retEq (fst (fst m)) x)
        ∙ cong (invEq (fst (fst m))) (isInjective→isMono up injective {fst d x} {fst d y} p) ∙ retEq (fst (fst m)) y
      value : pos 8 ℤ[ A₉ ]· σ²₉ ≡ fst g (pos 4 ℤ[ L.P.C ]· S.a)
      value = compare ∙ cong (fst up)
        (cong (pos 4 ℤ[ Binary ]·_) (sym (snd m)) ∙ sym (homPresℤ· d S.a (pos 4)))

    result : S.Mark A₉ σ²₉
    result = S.At.chart comm g mono σ²₉ value small

abstract
  nine : Live → T.∥ S.Mark A₉ σ²₉ ∥₁
  nine live = T.map At.result (marked live)
