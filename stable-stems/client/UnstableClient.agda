{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableClient where

-- The first index of π'Gr is one less than the homotopy degree.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'Iso)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Homotopy.Group.Pi3S2 public using (π₃S²≅ℤ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import StemSeven.CoprimeSplit using (product)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TwoRims using (four; five)
open import StemSeven.NoOneSix using (six)
import StemSeven.JamesFibre as F
open import StableStems.ClassicalLow public using (first; first-at-one)
open import SecondStem public using (second-stem)
open import StableStems.Third public using (third-stem)
open import StableStems.Vanishing public using (fourth-stem; fifth-stem)
open import MarkedSixth public using (sixth-stem; nonzero)
open import StableStems.SeventhRange public using (seventh-stem)
open import EtaSquareGroup public using (five-three)
open import StableStems.QuaternionicBoundary public using (six-three; seven-four)
open import StableStems.SixthSuspension public using (fifth-suspension-zero)
open import StableStems.Unstable public using (eleven-six)
import StableStems.Unstable as Old
import BS3Seventh as BS³
open import BS3OctonionicProjection using (projection; pointed-fibre; spherical)
open import UnstableHopf public using (circle; hopf)
import UnstableHopf as Hopf
import UnstableQuaternion as Quaternion
open import UnstableEta public using
  (seven-three; eight-three; seven-three-at-one; eight-three-at-one; a₇; a₈)
import UnstableEta as Eta
import UnstableFive as Five
import UnstableOctonion as Octonion
import UnstableTen as Ten
import UnstableSixImage as Image
import UnstableSixMono as Mono
import UnstableSixty as Sixty
import UnstableFiveMono as FiveMono
import UnstableThirty as Thirty
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as J
open import StemSeven.PrimaryAssembly using (james-nonzero)
open import StemSeven.JamesExplicitThree using (degree-three)
import UnstableNineBoundary as Bottom
import UnstableFibre as Fibre
import UnstableJamesImage as Top
import UnstableNineAlgebra as Algebra

-- Below the diagonal and on the diagonal, all positive degrees.
below : (m j : ℕ) → isContr (π' (suc m) (S₊∙ (2 + (m + j))))
below m j = connected-pi'-contractible {A = S₊∙ (2 + (m + j))} m
  (isConnectedSubtr {A = fst (S₊∙ (2 + (m + j)))} (suc m + 2) j
    (subst (λ k → isConnected k (fst (S₊∙ (2 + (m + j)))))
      (cong (λ n → suc n + j) (+-comm 2 m) ∙ +-comm (suc m + 2) j)
      (sphereConnected (2 + (m + j)))))

diagonal : (m : ℕ) → GroupEquiv (π'Gr m (S₊∙ (suc m))) ℤGroup
diagonal m = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ m)

-- The circle fibration.
four-three : GroupEquiv (ℤGroup/ 2) (π'Gr 3 (S₊∙ 3))
four-three = first 0

four-two : GroupEquiv (ℤGroup/ 2) (π'Gr 3 (S₊∙ 2))
four-two = compGroupEquiv four-three (hopf 1)

five-two : GroupEquiv (ℤGroup/ 2) (π'Gr 4 (S₊∙ 2))
five-two = compGroupEquiv five-three (hopf 2)

six-two : GroupEquiv (ℤGroup/ 12) (π'Gr 5 (S₊∙ 2))
six-two = compGroupEquiv six-three (hopf 3)

seven-two : GroupEquiv (ℤGroup/ 2) (π'Gr 6 (S₊∙ 2))
seven-two = compGroupEquiv seven-three (hopf 4)

eight-two : GroupEquiv (ℤGroup/ 2) (π'Gr 7 (S₊∙ 2))
eight-two = compGroupEquiv eight-three (hopf 5)

nine-two-comparison : GroupEquiv (π'Gr 8 (S₊∙ 3)) (π'Gr 8 (S₊∙ 2))
nine-two-comparison = hopf 6

-- The quaternionic splitting and its first three finite cases.
module Q = Quaternion.Given q chart

quaternionic : (m : ℕ) → GroupEquiv
  (DirProd (π'Gr (suc m) (S₊∙ 7)) (π'Gr m (S₊∙ 3)))
  (π'Gr (suc m) (S₊∙ 4))
quaternionic = Q.splitting

Pair = DirProd (ℤGroup/ 2) (ℤGroup/ 2)

eight-four : GroupEquiv Pair (π'Gr 7 (S₊∙ 4))
eight-four = compGroupEquiv (product (first 4) seven-three) (quaternionic 6)

nine-four : GroupEquiv Pair (π'Gr 8 (S₊∙ 4))
nine-four = compGroupEquiv (product (second-stem 3) eight-three) (quaternionic 7)

ten-four-splitting : GroupEquiv (DirProd (ℤGroup/ 24) (π'Gr 8 (S₊∙ 3))) (π'Gr 9 (S₊∙ 4))
ten-four-splitting = compGroupEquiv (product (third-stem 2) idGroupEquiv) (quaternionic 8)

twelve-four : GroupEquiv (π'Gr 11 (S₊∙ 4)) (π'Gr 10 (S₊∙ 3))
twelve-four = compGroupEquiv
  (Hopf.Boundary.boundary q 10 (fifth-stem 0) (fourth-stem 1))
  (invGroupEquiv (π'Iso 10 (F.On.chart q chart)))

module Low = Ten.Given projection spherical
open Low public using (Binary) renaming (ten-three to ten-three-with-kernel; eleven-four to eleven-four-with-kernel)

ten-two-with-kernel : GroupEquiv (DirProd (ℤGroup/ 15) Binary) (π'Gr 9 (S₊∙ 2))
ten-two-with-kernel = compGroupEquiv ten-three-with-kernel (hopf 7)

-- Suspension of the quaternionic summand.
private module AtFive = Five.Given q chart Eta.boundary four Eta.cases-eight (first 4) (first-at-one 4) (second-stem 3)
open AtFive public using (nine-five; ten-five)

-- The sixth and seventh unstable boundary cases of the octonionic fibration.
module Oct = Octonion.Given projection pointed-fibre

thirteen-seven : GroupEquiv (ℤGroup/ 2) (π'Gr 12 (S₊∙ 7))
thirteen-seven = Oct.thirteen-seven nonzero

thirteen-seven-at-one : fst (fst thirteen-seven) (1 , tt) ≡ Oct.mark
thirteen-seven-at-one = Oct.at-one nonzero

fourteen-seven : GroupEquiv (ℤGroup/ 120) (π'Gr 13 (S₊∙ 7))
fourteen-seven = BS³.Calculation.sphere-seven

fifteen-eight : GroupEquiv (π'Gr 14 (S₊∙ 8)) (DirProd ℤGroup (ℤGroup/ 120))
fifteen-eight = Old.Given.fifteen-eight projection spherical

-- Descend from the known π₁₄(S⁷) through the two James stages.
module Size = Image.Given projection spherical
module Six = Mono.Six fourteen-seven Size.single
module Lower = Sixty.Given projection spherical Six.thirteen-mono
open Lower public using (ten-three; eleven-four; six-injective) renaming (trivial to binary-trivial)

ten-two : GroupEquiv (ℤGroup/ 15) (π'Gr 9 (S₊∙ 2))
ten-two = compGroupEquiv ten-three (hopf 7)

thirteen-six : GroupEquiv (ℤGroup/ 60) (π'Gr 12 (S₊∙ 6))
thirteen-six = Sixty.thirteen-six Six.thirteen-mono Size.single fourteen-seven

twelve-six : GroupEquiv (ℤGroup/ 2) (π'Gr 11 (S₊∙ 6))
twelve-six = compGroupEquiv thirteen-seven (invGroupEquiv (Six.twelve six))

module AtEleven = Mono.Five Six.thirteen-mono Size.double thirteen-six

eleven-five : GroupEquiv (ℤGroup/ 2) (π'Gr 10 (S₊∙ 5))
eleven-five = compGroupEquiv twelve-six (invGroupEquiv (AtEleven.eleven five))

twelve-five : GroupEquiv (ℤGroup/ 30) (π'Gr 11 (S₊∙ 5))
twelve-five = Thirty.thirty Six.thirteen-mono FiveMono.injective Size.double thirteen-six

abstract
  double-injective : isInjective J.double
  double-injective x p = FiveMono.injective x (Six.thirteen-mono _ p)

  thirteen-six-suspension : fst B.Six.suspension (fst (fst thirteen-six) (1 , tt)) ≡
    pos 2 ℤ[ π'Gr 13 (S₊∙ 7) ]· fst (fst fourteen-seven) (1 , tt)
  thirteen-six-suspension =
    Sixty.Doubles.suspension-one B.Six.suspension Six.thirteen-mono Size.single fourteen-seven J.ToSeven.twice

  twelve-five-suspension : fst B.Five.suspension (fst (fst twelve-five) (1 , tt)) ≡
    pos 2 ℤ[ π'Gr 12 (S₊∙ 6) ]· fst (fst thirteen-six) (1 , tt)
  twelve-five-suspension =
    Thirty.suspension-one Six.thirteen-mono FiveMono.injective Size.double thirteen-six

-- Use both exact sequences associated to the second James stage.
private
  module N = Bottom.Given james-nonzero degree-three
  module I = Top.On double-injective eleven-four

abstract
  nine-three : GroupEquiv (ℤGroup/ 3) (π'Gr 8 (S₊∙ 3))
  nine-three = Algebra.solve (π'Gr 8 (S₊∙ 3)) Bottom.A Bottom.F (π'Gr 10 (S₊∙ 8)) Fibre.A
    ten-four-splitting N.a Bottom.b Fibre.δ Fibre.forget (third-stem 3) (Fibre.chart eleven-five)
    N.ai Bottom.bs N.ba N.ab Fibre.exact I.forward I.backward

nine-two : GroupEquiv (ℤGroup/ 3) (π'Gr 8 (S₊∙ 2))
nine-two = compGroupEquiv nine-three nine-two-comparison

ten-four : GroupEquiv (DirProd (ℤGroup/ 24) (ℤGroup/ 3)) (π'Gr 9 (S₊∙ 4))
ten-four = compGroupEquiv (product idGroupEquiv nine-three) ten-four-splitting
