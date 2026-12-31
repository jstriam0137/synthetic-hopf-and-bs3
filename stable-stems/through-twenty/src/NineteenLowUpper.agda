{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenLowUpper where

-- Propagate the sharp dyadic bounds 16, 256, 16 through the two
-- consecutive EHP sequences. The H₆ family removes a factor of 16.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-extension; group-equiv-bound; fin-bound)
open import CyclicKernel using (product)
open import ThreeByThree using (Period)
open import KernelLabels using (restricted)
open import ChosenCharts using (C; _⊕_)
open import BinaryBounds using (Upper; Image; module Along)
open import NineteenSixExact using (A₅; A₆; c₅; c₆; E₅)
open import NineteenSixBound using (E₆; module Kernel)
import BinaryDescent
import NineteenFifthImage

A₇ = π'Gr 25 (S₊∙ 7)
c₇ = π'-comm 24 {A = S₊∙ 7}
module From (e : GroupEquiv (C 8 ⊕ C 2) (Torsion.group A₇ c₇ 8))
  (period : (k : ℕ) (x : fst A₇) → Period (2 ^ k) A₇ x → Period 8 A₇ x) where
  private
    abstract
      small : Bound 16 (fst (Torsion.group A₇ c₇ 8))
      small = group-equiv-bound e (product (fin-bound 8) (fin-bound 2))

  abstract
    seven : Upper {A₇} 16 c₇
    seven r l a = T.map (λ { (v , t) → v , λ i j p →
      kerGroup≡ (Torsion.scale A₇ c₇ (2 ^ r)) (cong fst (t i j p)) })
      (small l (λ i → fst (a i) , period r (fst (a i)) (snd (a i))))

    six : Kernel.BoundAt 16 → Upper {A₆} 256 c₆
    six kernel r = group-extension {m = 16} {n = 16} (restricted c₆ E₆ r)
      (Along.via c₆ c₇ E₆ 16 seven r) (kernel r)

    image : Kernel.BoundAt 16 → Image 16 c₅ E₅
    image kernel = NineteenFifthImage.image (six kernel)

    five : Kernel.BoundAt 16 → isInjective E₅ → Upper {A₅} 16 c₅
    five kernel mono = BinaryDescent.Step.inject c₅ c₆ E₅ mono 16 (image kernel)
