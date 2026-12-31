{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenBinaryAscent where

-- Propagate a single lower bound from S¹⁰ all the way up the
-- diagonal. At odd spheres use finiteness to compare images.
-- At S¹⁸ compare in S¹⁷ modulo the attaching map instead.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StableSecond using (second-stem)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (two)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import EighthClassification using (eighth-stem)
open import FiniteKernelLift using (chart)
open import OddSphereFiniteness using (module Odd)
open import BinaryAscent using (Lower)
open import EighteenUpperColumns hiding (sixteen; seventeen; eighteen)
open import EighteenBinaryBounds hiding (twelve; thirteen; fourteen; fifteen; sixteen; seventeen; eighteen; nineteen)
open import EighteenTenFibre using (E₁₀; P; module On)
import TenLetterComparison as Test
import EighteenTenBound as Ten
import EighteenTenLine as Line
import EighteenElevenMono as Mono
import EighteenMiddleColumns as Mid
import SeventeenTen
import BinaryExpansion
import BinaryKernelBound
import FiniteKernelComparison

private
  module K₁₀ = BinaryKernelBound.At (c 10) E₁₀ using (bound)
  module K₁₂ = BinaryKernelBound.At (c 12) E₁₂ using (BoundAt; bound)
  module K₁₃ = BinaryKernelBound.At (c 13) Mid.E₁₃ using (via-mono)
  module K₁₄ = BinaryKernelBound.At (c 14) Mid.E₁₄ using (via-mono)
  module K₁₆ = BinaryKernelBound.At (c 16) E₁₆ using (BoundAt; bound; via)
  module K₁₇ = BinaryKernelBound.At (c 17) E₁₇ using (BoundAt; bound; values)

  module Begin (h : Test.James) (p : Test.Agreement h) where
    module J = On h p
    module Step = BinaryExpansion.Across (c 10) (c 11) E₁₀ J.H₁₁
      J.annihilate (J.onto-H SeventeenTen.zero) (Odd.bounded 4 17)
      4 1 (chart 2 2 (fst (eighth-stem 11))) (λ _ → Ten.two _) using (lift-family)
    abstract
      first : Lower {A 10} 32 (c 10) → Lower {A 11} 64 (c 11)
      first = Step.lift-family 2 16 (K₁₀.bound 2 (fst P) (J.lift Line.two) Line.small)
        (isFinSet→Discrete (Odd.finite 4 17))

  module U₁₂ = BinaryExpansion.Across (c 11) (c 12) Eleven.E H₁₂ Eleven.suspends
    Ten.onto bounded₁₂ 16 4 LowerSeventh.family LowerSeventh.member using (embed)
  module U₁₃ = BinaryExpansion.Across (c 12) (c 13) E₁₂ Mid.H₁₃ Mid.Twelve.suspends
    Mid.lower (Odd.bounded 5 17) 2 1 Sixth.family Sixth.member using (lift-family)
  module U₁₆ = BinaryExpansion.Across (c 15) (c 16) Mid.E₁₅ Mid.H₁₆ Mid.J.suspends
    Mid.upper bounded₁₆ 8 3 LowerThird.family LowerThird.member using (embed)

  module Q = FiniteKernelComparison.Along Seventeen.Current.attaching E₁₇ Seventeen.Current.killed
    (Seventeen.Current.preimage (14 , refl) (13 , refl)) 2 (fst (second-stem 29))
    (isFinSet→Discrete (Odd.finite 7 17)) using (compare)

  abstract
    bound₁₂ : K₁₂.BoundAt 16
    bound₁₂ = K₁₂.bound 16 (fst Twelve.Current.attaching ∘ fst Seventh.line)
      (λ r x t q → Seventh.At.binary (two 7) (π'-comm 28 {A = S₊∙ 23})
        Twelve.Current.attaching r x t (Twelve.Current.preimage (4 , refl) (3 , refl) x q))
      (source-bound (fst Twelve.Current.attaching ∘ fst Seventh.line) (fin-bound 16))

    bound₁₆ : K₁₆.BoundAt 8
    bound₁₆ = K₁₆.bound 8 (fst Sixteen.Current.attaching ∘ fst Third.line)
      (λ r x t q → Third.At.binary (two 1) (π'-comm 32 {A = S₊∙ 31})
        Sixteen.Current.attaching r x t (Sixteen.Current.preimage (12 , refl) (11 , refl) x q))
      (source-bound (fst Sixteen.Current.attaching ∘ fst Third.line) (fin-bound 8))

    bound₁₇ : K₁₇.BoundAt 2
    bound₁₇ = K₁₇.bound 2 (fst Seventeen.Current.attaching)
      (λ _ x _ → Seventeen.Current.preimage (14 , refl) (13 , refl) x)
      (source-bound (fst Seventeen.Current.attaching) (Chart.bound 1 (Stem.G 2 29) (second-stem 29)))

module From (low : Lower {A 10} 32 (c 10)) where
  abstract
    eleven : Lower {A 11} 64 (c 11)
    eleven = T.rec T.squash₁ (λ { (h , p) → Begin.first h p low }) Test.extension

    twelve : Lower {A 12} 1024 (c 12)
    twelve = U₁₂.embed 64 Mono.injective (isFinSet→Discrete (Odd.finite 4 17)) eleven

    thirteen : Lower {A 13} 128 (c 13)
    thirteen = U₁₃.lift-family 16 64 bound₁₂ (isFinSet→Discrete (Odd.finite 5 17)) twelve

    fourteen : Lower {A 14} 128 (c 14)
    fourteen = K₁₃.via-mono (c 14) 128 Mid.thirteen thirteen

    fifteen : Lower {A 15} 128 (c 15)
    fifteen = K₁₄.via-mono (c 15) 128 Mid.fourteen fourteen

    sixteen : Lower {A 16} 1024 (c 16)
    sixteen = U₁₆.embed 128 Mid.fifteen (isFinSet→Discrete (Odd.finite 6 17)) fifteen

    seventeen : Lower {A 17} 128 (c 17)
    seventeen = K₁₆.via (c 17) 8 128 bound₁₆ (isFinSet→Discrete (Odd.finite 7 17)) sixteen

    eighteen : Lower {A 18} 64 (c 18)
    eighteen = K₁₇.values (c 18) 2 64 bound₁₇ (λ _ x y → Q.compare (fst x) (fst y)) seventeen
