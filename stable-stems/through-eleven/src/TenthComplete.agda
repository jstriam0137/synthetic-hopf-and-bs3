{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthComplete where

-- The marked tenth stem, with no choice of nullhomotopies or of
-- a Moore representative in the statement of the equivalences.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableStems.Range using (module Stem)
open import ThirdAction public using (vanishing)
open import TenthMarks public using (μη; β₁; two; three; singleton)
open import TenthDetection public using (mu-eta)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import StemSeven.CoprimeSplit using (product)
open import TenthSuspensions using (A)
import TenthCharts as Charts
import MuClassification as Moore
import BetaTriple
import BetaFive
import TenthAndEleventh as Earlier
import FivePrimary
import FourthTest
import ThirdCellTest
import OddOrder
import TenthMarks as Marks
import TenthDetection
import SpectrumCharts as Sections

module Five where
  open FivePrimary public
module Seven = Earlier.Seven

abstract
  extend-hopf : Earlier.OverHopf
  extend-hopf = transport (sym Earlier.hopf) vanishing

  extend-eight : Earlier.OverEight
  extend-eight = transport (sym Earlier.eight) vanishing

  survives : FourthTest.Survives
  survives = ThirdCellTest.null-action vanishing

module Unstable = OddOrder.FromProduct survives
open Unstable.Marked public using (nonzero)
open Unstable.Marked.OddMark public using (odd)

chart : GroupEquiv (ℤGroup/ 6) (Stem.G 10 0)
chart = Marks.Detected.chart mu-eta nonzero TenthDetection.upper

private module M = GroupStr (snd (Stem.G 10 0))

abstract
  at-one : fst (fst chart) (1 , tt) ≡ μη M.· β₁
  at-one = Marks.at-one

  at-three : fst (fst chart) (3 , tt) ≡ μη
  at-three = Marks.at-three

  at-four : fst (fst chart) (4 , tt) ≡ β₁
  at-four = Marks.at-four

module Along {G : Group₀} (e : GroupEquiv (Stem.G 10 0) G) where
  private module N = GroupStr (snd G)
  equivalence : GroupEquiv (ℤGroup/ 6) G
  equivalence = compGroupEquiv chart e

  mu-eta-image = fst (fst e) μη
  beta = fst (fst e) β₁

  abstract
    residue-one : fst (fst equivalence) (1 , tt) ≡ mu-eta-image N.· beta
    residue-one = cong (fst (fst e)) at-one ∙ IsGroupHom.pres· (snd e) μη β₁

    residue-three : fst (fst equivalence) (3 , tt) ≡ mu-eta-image
    residue-three = cong (fst (fst e)) at-three

    residue-four : fst (fst equivalence) (4 , tt) ≡ beta
    residue-four = cong (fst (fst e)) at-four

module Stable (k : ℕ) = Along (Stem.stabilize 10 k)
module Spectrum (k : ℕ) = Along (Sections.from-base 10 k)

stable : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Stem.G 10 k)
stable = Stable.equivalence

spectrum : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Sections.G 10 k)
spectrum = Spectrum.equivalence

abstract
  compare : (k : ℕ) (v : fst (ℤGroup/ 6)) →
    fst (fst (spectrum k)) v ≡
      fst (fst (Sections.from-stem 10 k)) (fst (fst (stable k)) v)
  compare k v = natural (fst (fst chart) v)
    where
    natural : (x : fst (Stem.G 10 0)) → fst (fst (Sections.from-base 10 k)) x ≡
      fst (fst (Sections.from-stem 10 k)) (fst (fst (Stem.stabilize 10 k)) x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      Sections.from-base-on-representative 10 k f
        ∙ cong (fst (fst (Sections.from-stem 10 k))) (sym (Stem.on-representative 10 f k))

-- The lower end of the diagonal π_{n+10}(Sⁿ). The odd factor at
-- S⁷ uses the bracket on S⁷, whose fifth suspension is −β₁.
module Lower where
  open Unstable public using (five; six; order-nine; module At; kernel-chart; descends)
  open BetaTriple public using () renaming (nine to nine-times)
  open BetaFive public using (Member; exists; image)

  D = DirProd (ℤGroup/ 2) (ℤGroup/ 3)
  P = DirProd (ℤGroup/ 8) D
  Q = DirProd (ℤGroup/ 24) P
  R = DirProd (ℤGroup/ 4) D
  S = DirProd (ℤGroup/ 2) D

  private
    d : GroupEquiv D Charts.D
    d = product idGroupEquiv odd

    p : GroupEquiv P Charts.P
    p = product idGroupEquiv d

  module With (c : Moore.Candidate) where
    private module U = Charts.With c

    seven : GroupEquiv P (A 7)
    seven = compGroupEquiv p U.seven

    eight : GroupEquiv Q (A 8)
    eight = compGroupEquiv (product idGroupEquiv p) U.eight

    nine : GroupEquiv P (A 9)
    nine = compGroupEquiv p U.nine

    ten : GroupEquiv R (A 10)
    ten = compGroupEquiv (product idGroupEquiv d) U.ten

    eleven : GroupEquiv S (A 11)
    eleven = compGroupEquiv (product idGroupEquiv d) U.eleven

  abstract
    seventeen-seven : T.∥ GroupEquiv P (A 7) ∥₁
    seventeen-seven = T.map With.seven Moore.exists

    eighteen-eight : T.∥ GroupEquiv Q (A 8) ∥₁
    eighteen-eight = T.map With.eight Moore.exists

    nineteen-nine : T.∥ GroupEquiv P (A 9) ∥₁
    nineteen-nine = T.map With.nine Moore.exists

    twenty-ten : T.∥ GroupEquiv R (A 10) ∥₁
    twenty-ten = T.map With.ten Moore.exists

    twenty-one-eleven : T.∥ GroupEquiv S (A 11) ∥₁
    twenty-one-eleven = T.map With.eleven Moore.exists
