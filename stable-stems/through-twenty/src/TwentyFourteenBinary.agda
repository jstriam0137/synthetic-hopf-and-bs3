{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFourteenBinary where

-- The marked 15σ-line accounts for the complete kernel on S¹⁴.
-- The other summand is already visible on S⁷ and survives past S¹⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.BoundTransfers using (fin-bound)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import TwentyRimBound using (A; c; E₁₃; E₁₄; P₁₄; module B; fourteen)
open import TwentyRimTransfer using (module R₁₄; module Y)
open import TwentySeventhLong using (up; exists)
import TwentyMiddleSizes
import TwentyLowerAscent
import TwentyStableImage
import IndexedSuspensions as I
import BinaryBlock
import BinaryFullKernel

module Size = TwentyMiddleSizes.From TwentyLowerAscent.seven
private
  module K = BinaryFullKernel.At (c 14) E₁₄ 7 16 Size.fourteen-low
    (R₁₄.via 8 TwentyStableImage.fifteen) using (monic)
open B public using (axis)
abstract
  mono : isInjective axis
  mono = K.monic axis (fin-bound 16) B.cover

  killed : (i : Fin 16) → isInKer E₁₄ (fst axis i)
  killed i = Y.Current.killed (fst B.Seventh.line i)

  short : (i : Fin 16) → Period 16 (A 14) (fst axis i)
  short i = send {n = 16} P₁₄ _ (B.Seventh.member i)

Model = C 16 ⊕ C 8
Binary = Torsion.group (A 14) (c 14) 16
Long = Σ[ x ∈ fst (A 13) ] Period 8 (A 13) x × (¬ Period 4 (A 15) (fst E₁₄ (fst E₁₃ x)))

abstract
  long : T.∥ Long ∥₁
  long = T.map (λ { (v , t , p) → fst (iterate 26 6 6) v , send {n = 8} (iterate 26 6 6) v t ,
    λ h → p (subst (Period 4 (A 46)) (sym (I.Classes.unpack 65 45 _ _ (split 26 6 8 31 v)))
      (send {n = 4} (iterate 34 14 31) _ h)) }) exists

module With (u : Long) where
  x = fst E₁₃ (fst u)
  private
    module V = BinaryBlock.Split (c 14) E₁₄ axis mono killed x
      (send {n = 8} E₁₃ _ (fst (snd u))) (snd (snd u)) using (module Full)
  open V.Full 4 16 (1 , refl) (idEquiv _) short fourteen public
    using (chart; exponent; first; last)

abstract
  chart : T.∥ GroupEquiv Model Binary ∥₁
  chart = T.map With.chart long
