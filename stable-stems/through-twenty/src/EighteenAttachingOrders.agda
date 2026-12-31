{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenAttachingOrders where

-- The equality cases force the Whitehead columns. This determines
-- their precise 2-primary orders without computing secondary operations.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (two)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.BoundTransfers using (fin-bound)
open import BinaryAscent using (Lower)
open import EighteenUpperColumns using (module Sixteen; module Seventeen; module Eighteen; E₁₆; E₁₇; E₁₈)
open import EighteenBinaryBounds
import BinaryFullKernel as Full
import EighteenBinaryAscent as Low

P₁₂ = compGroupHom Seventh.line Twelve.Current.attaching
P₁₆ = compGroupHom Third.line Sixteen.Current.attaching
P₁₇ = Seventeen.Current.attaching
P₁₈ = Eighteen.Current.attaching

module From (low : Lower {A 10} 32 (c 10)) where
  module X = Low.From low
  private
    module K₁₂ = Full.At (c 12) E₁₂ 63 16 X.twelve image₁₂
    module K₁₆ = Full.At (c 16) E₁₆ 127 8 X.sixteen (R₁₆.via 128 seventeen)
    module K₁₇ = Full.At (c 17) E₁₇ 63 2 X.seventeen (R₁₇.via 64 eighteen)
    module K₁₈ = Full.At (c 18) E₁₈ 31 2 X.eighteen (R₁₈.via 32 nineteen)

  abstract
    twelve-mono : isInjective P₁₂
    twelve-mono = K₁₂.monic P₁₂ (fin-bound 16) λ r x t q →
      Seventh.At.binary (two 7) (π'-comm 28 {A = S₊∙ 23})
        Twelve.Current.attaching r x t (Twelve.Current.preimage (4 , refl) (3 , refl) x q)

    sixteen-mono : isInjective P₁₆
    sixteen-mono = K₁₆.monic P₁₆ (fin-bound 8) λ r x t q →
      Third.At.binary (two 1) (π'-comm 32 {A = S₊∙ 31})
        Sixteen.Current.attaching r x t (Sixteen.Current.preimage (12 , refl) (11 , refl) x q)

    seventeen-mono : isInjective P₁₇
    seventeen-mono = K₁₇.monic P₁₇ (Chart.bound 1 (Stem.G 2 29) (second-stem 29))
      (λ _ x _ → Seventeen.Current.preimage (14 , refl) (13 , refl) x)

    eighteen-mono : isInjective P₁₈
    eighteen-mono = K₁₈.monic P₁₈ (Chart.bound 1 (Stem.G 1 32) (first 32))
      (λ _ x _ → Eighteen.Current.preimage (16 , refl) (15 , refl) x)
