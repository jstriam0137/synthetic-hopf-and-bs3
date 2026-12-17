{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenPrimary where

private
  module ElevenSeven where
    -- The marked 7-primary chart is functorial along suspension maps
    -- satisfying the lifting square for multiplication by seven.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
    open import Cubical.Algebra.Group.MorphismProperties using
      (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import SuspensionComposition using (iterate)
    open import StableStems.Range using (module Stem)
    open import MultipleLift using (Divides; module By)
    import PrimeTransfer
    import SevenLow as Low

    module Move (B : Group₀) (c : Comm B) (E : GroupHom Low.G B) (lift : Divides 7 E) where
      module Seven = Torsion B c 7
      module P = PrimeTransfer.Along 7 Low.comm c E lift Low.reduced
      open P public using (reduce; target; equivalence)

      chart : GroupEquiv (ℤGroup/ 7) Seven.group
      chart = compGroupEquiv {F = ℤGroup/ 7} {G = Low.Seven.group} {H = Seven.group}
        Low.chart equivalence

      element = fst E Low.element
      mark : fst Seven.group
      mark = fst P.hom Low.mark

      at-one : fst (fst chart) (1 , tt) ≡ mark
      at-one = cong (fst P.hom) Low.at-one

      nonzero : ¬ (element ≡ GroupStr.1g (snd B))
      nonzero p = Low.nonzero (P.reflect Low.element Low.period p)

    module Range = Stem 11

    E¹⁰ : GroupHom Low.G (Range.G 0)
    E¹⁰ = iterate 13 2 10

    module Stable (lift : Divides 7 E¹⁰) (k : ℕ) where
      E = compGroupHom E¹⁰ (GroupEquiv→GroupHom (Range.stabilize k))
      square : Divides 7 E
      square = By.compose 7 E¹⁰ (GroupEquiv→GroupHom (Range.stabilize k)) lift
        (By.equivalence 7 (Range.stabilize k))

      open Move (Range.G k) (π'-comm (k + 22) {A = S₊∙ (Range.dimension k)}) E square public

-- The prime seven in stem eleven. Each chart carries residue one
-- to the image of the same projective obstruction on the three-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; π-comm; π'Gr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import SuspensionComposition using (iterate)
open import MultipleLift using (Divides; module By)
import SpectrumCharts as Truncation
private module Pass = ElevenSeven
import EleventhTransfer as Step
import SevenLow

module Three = SevenLow

private
  abstract
    to-seven : Divides 7 (iterate 13 2 4)
    to-seven = By.compose 7 (iterate 13 2 2) (iterate 15 4 2) Step.three Step.five

    to-nine : Divides 7 (iterate 13 2 6)
    to-nine = By.compose 7 (iterate 13 2 4) (iterate 17 6 2) to-seven Step.middle

    to-eleven : Divides 7 (iterate 13 2 8)
    to-eleven = By.compose 7 (iterate 13 2 6) (iterate 19 8 2) to-nine Step.nine

module Five = Pass.Move (π'Gr 15 (S₊∙ 5)) (π'-comm 14 {A = S₊∙ 5}) (iterate 13 2 2) Step.three
module Seven = Pass.Move (π'Gr 17 (S₊∙ 7)) (π'-comm 16 {A = S₊∙ 7}) (iterate 13 2 4) to-seven
module Nine = Pass.Move (π'Gr 19 (S₊∙ 9)) (π'-comm 18 {A = S₊∙ 9}) (iterate 13 2 6) to-nine
module Eleven = Pass.Move (π'Gr 21 (S₊∙ 11)) (π'-comm 20 {A = S₊∙ 11}) (iterate 13 2 8) to-eleven
module Stable = Pass.Stable Step.seven

module Spectrum (k : ℕ) where
  read = GroupEquiv→GroupHom (Truncation.from-base 11 k)
  E = compGroupHom Pass.E¹⁰ read
  square : Divides 7 E
  square = By.compose 7 Pass.E¹⁰ read Step.seven (By.equivalence 7 (Truncation.from-base 11 k))
  open Pass.Move (Truncation.G 11 k) (π-comm 9) E square public
