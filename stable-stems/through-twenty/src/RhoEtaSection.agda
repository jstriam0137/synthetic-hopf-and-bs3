{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoEtaSection where

-- Evaluate the (15,1) pairing in every sphere-spectrum section
-- retaining degree 16. In particular ρ₍₂₎η is the marked second axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import SpectrumCharts using (G; class; from-base)
open import SpectrumPairings using (read)
open import MarkedRightProduct using (read-raised; module Right)
open import SuspendedEtaChain using (η₃)
open import HopfWitnesses using (η₆₀)
open import FifteenComplete using (Model; long)
open import EighthClassification using (Klein)
open import SixteenCharts using (j)
import IndexedSuspensions as I
import RhoEtaProduct
import RhoEtaCoordinates as Calculation
import FifteenComplete as Source
import SixteenMarked as Target

module Section (k : ℕ) where
  module A = Source.Section (suc k)
  module B = Target.Section k
  private
    left = read 15 (suc k) 29
    right = read 1 (15 + k) 57
    out = read 16 k 28

  η = class 1 (15 + k) η₃
  abstract
    right-class : fst (fst right) η ≡ ∣ η₆₀ ∣₂
    right-class = I.Classes.unpack 60 59 _ _ (read-raised 1 (15 + k) 57 η₃)

  module M = Right 59 60 (S₊∙ 46) left right out η η₆₀ right-class
  open M public using (product)

  by-η : GroupHom Model Klein
  by-η = compGroupHom (GroupEquiv→GroupHom A.equivalence) (compGroupHom product B.coordinates)

  private
    back = GroupEquiv→GroupHom (invGroupEquiv out)
    index : fst Model → Cubical.Data.Int.Base.ℤ
    index x = pos (fst (fst (fst x)))

    abstract
      read-input : (x : fst Model) → fst (fst left) (fst (fst A.equivalence) x)
        ≡ fst (fst (Source.fifteenth-stem 29)) x
      read-input x = cong (fst (fst (Stem.stabilize 15 29)))
        (retEq (fst (from-base 15 (suc k))) (fst (fst Source.Charts.stable) x))

  abstract
    evaluate : (x : fst Model) → fst product (fst (fst A.equivalence) x) ≡
      index x ℤ[ G 16 k ]· B.high
    evaluate x = sym (retEq (fst out) _) ∙ cong (fst back)
      (M.evaluate (fst (fst A.equivalence) x) ∙ cong (fst RhoEtaProduct.by-eta) (read-input x)
        ∙ Calculation.evaluate x)
      ∙ homPresℤ· back Target.filtration-seven (index x)

    coordinates : (x : fst Model) → fst by-η x ≡ index x ℤ[ Klein ]· j
    coordinates x = cong (fst B.coordinates) (evaluate x)
      ∙ homPresℤ· B.coordinates B.high (index x)
      ∙ cong (index x ℤ[ Klein ]·_) B.reads-high

    generator : fst product (fst (fst A.equivalence) long) ≡ B.high
    generator = evaluate long ∙ GroupStr.·IdR (snd (G 16 k)) B.high

import EtaStarSection as Next
import SeventeenMarked

-- Compare the two iterated products at the common cutoff 17.
abstract
  square : fst Next.product (fst (Section.product 1) (fst (fst (Source.spectrum 2)) long))
    ≡ SeventeenMarked.Section.eighth 0
  square = cong (fst Next.product) (Section.generator 1)
    ∙ sym (retEq (fst Next.target) _)
    ∙ cong (invEq (fst Next.target)) (Next.read-product Target.filtration-seven)

-- Read the same pairing in invariant factors. Its output only depends
-- on the parity of the coefficient of the order-480 generator.
open import Cubical.Data.Fin.Base using (fzero; fone)
open import BinaryQuotientTest using (exchange)
open import FifteenComplete using (Integral)
import CyclicAxes

module IntegralAction (k : ℕ) where
  private
    module A = Source.IntegralSection (suc k)
    module P = Section k
    module B = Target.Section k
    module X = CyclicAxes.With 0 478 {Integral} exchange
    h = compGroupHom (GroupEquiv→GroupHom A.equivalence) P.product
    module Y = GroupStr (snd (G 16 k))

  abstract
    generator : fst P.product A.generator ≡ B.high
    generator = cong (fst P.product) A.first
      ∙ P.evaluate ((fone , fzero) , fone , fone) ∙ Y.·IdR B.high

    annihilated : fst h (fzero , fone) ≡ Y.1g
    annihilated = cong (fst P.product) A.second ∙ P.evaluate Source.short

    evaluate : (x : fst Integral) → fst P.product (fst (fst A.equivalence) x)
      ≡ pos (fst (fst x)) ℤ[ G 16 k ]· B.high
    evaluate = X.Map.second h annihilated generator

abstract
  integral-square : fst Next.product
    (fst (Section.product 1) (Source.IntegralSection.generator 2))
      ≡ SeventeenMarked.Section.eighth 0
  integral-square = cong (fst Next.product)
    (IntegralAction.generator 1 ∙ sym (Section.generator 1)) ∙ square
