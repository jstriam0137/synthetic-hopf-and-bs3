{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthCharts where

-- A common parameter for the 3-primary summand.
-- In the unstable charts only the lift of μη depends on a choice.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.CyclicPower using (module Generated)
open import StableStems.Range using (module Stem)
open import CyclicStabilization using (combine)
open import TenthSuspensions using (A; E₉; E₁₀)
open import TenthDescent using (E₅; onto-five)
open import OctonionicSquare using (module Tenth)
open import TenthSplit public using (D; Odd; chart; period; odd-bound; formula)
open import MuClassification using (Candidate; exists)
open import SeventhDetection using (module On; lifted; two)
import TenthCyclic as K
import TenthDetection as Detect
import OddTenth
import FifthInjection
import NextTargets
import SpectrumCharts as Spectrum

five-six : GroupEquiv (A 5) (A 6)
five-six = BijectionIsoToGroupEquiv (bijIso E₅ FifthInjection.injective onto-five)

stable : (k : ℕ) → GroupEquiv D (Stem.G 10 k)
stable k = compGroupEquiv chart (Stem.stabilize 10 k)

spectrum : (k : ℕ) → GroupEquiv D (Spectrum.G 10 k)
spectrum k = compGroupEquiv chart (Spectrum.from-base 10 k)

P = DirProd (ℤGroup/ 8) D
Q = DirProd (ℤGroup/ 24) P
R = DirProd (ℤGroup/ 4) D
S = DirProd (ℤGroup/ 2) D

module With (c : Candidate) where
  private
    u = fst lifted (On.m c)
    module V = GroupStr (snd (A 12))
    module M = Generated (A 7) u 1 (two (On.m c))

    include : GroupHom Odd (A 7)
    include = fst , makeIsGroupHom (λ _ _ → refl)

    start = combine (π'-comm 15 {A = S₊∙ 7}) M.hom include
    at-nine = compGroupHom start Tenth.double
    at-ten = compGroupHom at-nine E₉
    at-eleven = compGroupHom at-ten E₁₀

    abstract
      lifts : (x : fst D) → fst OddTenth.stable (fst start x) ≡ fst (fst chart) x
      lifts (i , b) = IsGroupHom.pres· (snd OddTenth.stable) _ _
        ∙ cong (V._· fst OddTenth.stable (fst b))
          (homPresℤ· OddTenth.stable u (pos (fst i))
            ∙ cong (pos (fst i) ℤ[ A 12 ]·_) (Detect.second-axis c))
        ∙ sym (formula i b)

  seven : GroupEquiv P (A 7)
  seven = K.Seven.Section.chart start chart lifts

  eight : GroupEquiv Q (A 8)
  eight = compGroupEquiv (GroupEquivDirProd idGroupEquiv seven) NextTargets.eighteen-eight

  nine : GroupEquiv P (A 9)
  nine = K.Nine.Section.chart at-nine chart lifts

  ten : GroupEquiv R (A 10)
  ten = K.Ten.Section.chart at-ten chart lifts

  eleven : GroupEquiv S (A 11)
  eleven = K.Last.Section.chart at-eleven chart lifts

abstract
  seventeen-seven : T.∥ GroupEquiv P (A 7) ∥₁
  seventeen-seven = T.map With.seven exists

  eighteen-eight : T.∥ GroupEquiv Q (A 8) ∥₁
  eighteen-eight = T.map With.eight exists

  nineteen-nine : T.∥ GroupEquiv P (A 9) ∥₁
  nineteen-nine = T.map With.nine exists

  twenty-ten : T.∥ GroupEquiv R (A 10) ∥₁
  twenty-ten = T.map With.ten exists

  twenty-one-eleven : T.∥ GroupEquiv S (A 11) ∥₁
  twenty-one-eleven = T.map With.eleven exists
