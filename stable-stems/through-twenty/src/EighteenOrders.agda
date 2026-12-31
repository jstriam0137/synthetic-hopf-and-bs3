{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenOrders where

-- Counting from both ends of the eighteenth diagonal. The lower
-- family on S³ comes from two Moore lifts. The upper bound starts
-- with the stable stem. No choices of generators need to agree.

open import Cubical.Foundations.Prelude
open import BinaryAscent using (Lower)

private module EighteenBinarySizes where
  -- The two inequalities meet all the way from S⁷ to S¹⁹.
  -- Size is the mere existence of an enumeration of the entire
  -- 2-primary subgroup. It makes no claim about invariant factors.
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StableStems.ClassicalLow using (first)
  open import StableStems.Range using (module Stem)
  open import StemThree.FiniteFamilyBound using (source-bound)
  open import OddSphereFiniteness using (module Odd)
  open import BinarySaturation using (Size; module At)
  open import EighteenUpperColumns using (module Eighteen; E₁₈)
  open import EighteenBinaryBounds as B using (A; c)
  import BinaryKernelBound
  import EighteenEightAscent as Low
  import EighteenBinaryAscent as High
  import EighteenLowerBounds as L
  import EighteenTenBound as M

  module From (low : Lower {A 7} 16 (c 7)) where
    module X = Low.From low using (eight; nine; ten)
    module Y = High.From X.ten
      using (eighteen; eleven; fifteen; fourteen; seventeen; sixteen; thirteen; twelve)
    private module K = BinaryKernelBound.At (c 18) E₁₈ using (bound; via)

    abstract
      last : Lower {A 19} 32 (c 19)
      last = K.via (c 19) 2 32 (K.bound 2 (fst Eighteen.Current.attaching)
        (λ _ x _ → Eighteen.Current.preimage (16 , refl) (15 , refl) x)
        (source-bound (fst Eighteen.Current.attaching) (Chart.bound 1 (Stem.G 1 32) (first 32))))
        (isFinSet→Discrete (Odd.finite 8 17)) Y.eighteen

      seven : Size 16 (A 7)
      seven = At.size (c 7) 16 L.seven low

      eight : Size 128 (A 8)
      eight = At.size (c 8) 128 L.eight X.eight

      nine : Size 16 (A 9)
      nine = At.size (c 9) 16 L.nine X.nine

      ten : Size 32 (A 10)
      ten = At.size (c 10) 32 L.ten X.ten

      eleven : Size 64 (A 11)
      eleven = At.size (c 11) 64 M.eleven Y.eleven

      twelve : Size 1024 (A 12)
      twelve = At.size (c 12) 1024 B.twelve Y.twelve

      thirteen : Size 128 (A 13)
      thirteen = At.size (c 13) 128 B.thirteen Y.thirteen

      fourteen : Size 128 (A 14)
      fourteen = At.size (c 14) 128 B.fourteen Y.fourteen

      fifteen : Size 128 (A 15)
      fifteen = At.size (c 15) 128 B.fifteen Y.fifteen

      sixteen : Size 1024 (A 16)
      sixteen = At.size (c 16) 1024 B.sixteen Y.sixteen

      seventeen : Size 128 (A 17)
      seventeen = At.size (c 17) 128 B.seventeen Y.seventeen

      eighteen : Size 64 (A 18)
      eighteen = At.size (c 18) 64 B.eighteen Y.eighteen

      nineteen : Size 32 (A 19)
      nineteen = At.size (c 19) 32 B.nineteen last

private module EighteenSevenLower where
  -- The two incoming boundary labels leave at least sixteen
  -- different images under suspension.
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
  import Cubical.HITs.PropositionalTruncation as T
  open import StemThree.FiniteFamilyBound using (source-bound)
  open import StemThree.BoundTransfers using (fin-bound)
  open import OddSphereFiniteness using (module Odd)
  open import EighteenSixExact using (A₆; c₆; finite)
  open import EighteenEightBound using (A₇; c₇)
  open import EighteenSixBound using (E₆; module On; module Cup)
  import SevenRestriction as R
  import BinaryKernelBound

  module At (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
    open On h p
    module B = BinaryKernelBound.At c₆ E₆ using (compare; via)
    abstract
      ascent : Lower {A₆} 32 c₆ → Lower {A₇} 16 c₇
      ascent = B.via c₇ 2 16 (B.compare J₆.i (J₆.Count.monic finite) 2 edge cover (source-bound edge (fin-bound 2)))
        (isFinSet→Discrete (Odd.finite 2 17))

  abstract
    ascent : Lower {A₆} 32 c₆ → Lower {A₇} 16 c₇
    ascent a = T.rec T.squash₁ (λ { (h , p) → At.ascent h p a })
      (Cup.extension R.encode R.one R.u R.letter)

import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import BinarySaturation using (Size; module At)
open import EighteenBinaryBounds using (A; c)
open import EighteenThirdLift using (module Bit)
open import KleinByKlein using (Model)
open import EighteenFourthOrder as Start using (Whole; module Four)
import EighteenLowerBounds as L
import EighteenSixLower

import EighteenNineTenOrders
import EighteenAttachingOrders

abstract
  third : T.∥ GroupEquiv Model Bit.group ∥₁
  third = Start.third L.five

  fourth : T.∥ GroupEquiv Whole Four.group ∥₁
  fourth = Start.fourth L.five

  six-lower : Lower {A 6} 32 (c 6)
  six-lower = EighteenSixLower.ascent Start.five

  seven-lower : Lower {A 7} 16 (c 7)
  seven-lower = EighteenSevenLower.ascent six-lower

  five : Size 32 (A 5)
  five = At.size (c 5) 32 L.five Start.five

  six : Size 32 (A 6)
  six = At.size (c 6) 32 L.six six-lower

module Counts = EighteenBinarySizes.From seven-lower
open Counts public using (seven; eight; nine; ten; eleven; twelve;
  thirteen; fourteen; fifteen; sixteen; seventeen; eighteen; nineteen)
open EighteenNineTenOrders.From seven-lower public using (nine-mono; nonzero; bracket)
open EighteenAttachingOrders.From Counts.X.ten public using
  (twelve-mono; sixteen-mono; seventeen-mono; eighteen-mono)
