{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhCut where

-- π₂₆(S⁶) and π₂₇(S⁷) differ by a factor of sixteen on the binary part
-- at the proposed sharp bounds. The kernel estimate and the extra Hopf
-- bit are independent of any choice of James extension.

open import Cubical.Foundations.Prelude
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (isPropBound)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper)
open import SevenRestriction using (encode; u; one; letter)
open import OddSphereFiniteness using (module Odd)
open import FourteenSelected using (twenty-seven-thirteen)
open import TwentySeventhTransfer public using (A₆; A₇; E₆; c₆; c₇; module Kernel)
open import TwentySeventhColumn using (module Cup)
import NineteenSixKernel
import TwentySeventhColumn
import TwentySeventhHopf
import TwentySixthExact

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  module A = TwentySeventhColumn.At.Transfer h p
  module B = A.AtShort TwentySeventhHopf.chart (TwentySeventhHopf.At.short-lifts h p)
  module F = A.From twenty-seven-thirteen NineteenSixKernel.kernel (Odd.bounded 2 19)
  open F public using (family)
  open A public using (H)

  abstract
    kernel : Kernel.BoundAt 32
    kernel = B.kernel TwentySixthExact.finite (Odd.bounded 5 14)

  module Both = F.Given kernel

abstract
  kernel : Kernel.BoundAt 32
  kernel r = T.rec (isPropBound _ _) (λ { (h , p) → At.kernel h p r })
    (Cup.extension encode one u letter)

  six : Upper {A₇} 8 c₇ → Upper {A₆} 128 c₆
  six b r = T.rec (isPropBound _ _) (λ { (h , p) → At.Both.six h p b r })
    (Cup.extension encode one u letter)

  seven : Lower {A₆} 128 c₆ → Lower {A₇} 8 c₇
  seven a = T.rec T.squash₁ (λ { (h , p) →
    At.Both.seven h p (isFinSet→Discrete (Odd.finite 2 19)) a })
    (Cup.extension encode one u letter)
