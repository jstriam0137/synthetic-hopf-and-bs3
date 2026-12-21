{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Verification where

open import Summary
open import Cubical.Data.Nat using (suc; _+_)
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (S1-HSpace)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import Hopf.Homotopy.RealSign using (real-HSpace)
import Hopf.Homotopy.HSpaceNormalization as Normalize
import HopfInvariantOne.Continuation.BelowOctonionicWitness as Grid
import HopfInvariantOne.Continuation.SphericalHopfInvariantOne as HIO
import HopfInvariantOne.Continuation.SphericalDimensionReadback as Dimension
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Construction
import BS3OctonionicProjection as Oct
open import StableStems.Range using (module Stem)
import UnstableClient as U
import LowClassification as Low
import EighthClassification as Eight
import HigherStems as H
import ChosenCharts
import RimProjection
import TenthUnstable
import TwelfthSummary
import StemComplete
import ThirteenLow
import ThirteenBottomComplete
import ThirteenOctonionic
import ThirteenComplete
import ThirteenUpperCharts

private
  -- One simultaneous choice underlies the charts in stems 9–12.
  module Charts = ChosenCharts.All RimProjection.complete
  module Lower = TwelfthSummary.Coordinates (StemComplete.coordinates RimProjection.complete)
  module Upper = TwelfthSummary.Results StemComplete.results
  module D = Construction.Construction Polar.agreement
  module Q = Normalize.Coherence (S₊∙ 3) D.multiply D.unit-left D.unit-right

geometry : Geometry
Geometry.real geometry = real-HSpace
Geometry.complex geometry = S1-HSpace
Geometry.quaternionic geometry = Q.hspace
Geometry.octonionic geometry = Grid.octonionic-hspace
Geometry.only-four geometry n h = Dimension.read n (HIO.classification n h)
Geometry.BS³ geometry = D.BS3∙
Geometry.connected geometry = D.connected
Geometry.loops geometry = D.loops-sphere
Geometry.projection geometry = Oct.projection
Geometry.fibre geometry = Oct.pointed-fibre

stable : StableStems
StableStems.zero stable = λ k → invGroupEquiv (U.diagonal (suc (k + 0)))
StableStems.one stable = U.first
StableStems.two stable k = compGroupEquiv (U.second-stem 0) (Stem.stabilize 2 k)
StableStems.three stable = U.third-stem
StableStems.four stable = U.fourth-stem
StableStems.five stable = U.fifth-stem
StableStems.six stable = U.sixth-stem
StableStems.seven stable = U.seventh-stem
StableStems.eight stable = Eight.eighth-stem
StableStems.nine stable = Charts.nine
StableStems.ten stable = H.Ten.stable
StableStems.eleven stable = Charts.eleven
StableStems.twelve stable = Upper.stable
StableStems.thirteen stable = ThirteenComplete.stable

unstable : Unstable
Unstable.diagonal unstable = U.diagonal
Unstable.circle unstable = U.circle
Unstable.fifteen-four-splitting unstable = compGroupEquiv
  (GroupEquivDirProd Eight.fifteen-seven idGroupEquiv) (U.quaternionic 13)
Unstable.three-two unstable = invGroupEquiv U.π₃S²≅ℤ
Unstable.four-two unstable = U.four-two
Unstable.five-two unstable = U.five-two
Unstable.six-two unstable = U.six-two
Unstable.seven-two unstable = U.seven-two
Unstable.eight-two unstable = U.eight-two
Unstable.nine-two unstable = U.nine-two
Unstable.ten-two unstable = U.ten-two
Unstable.eleven-two unstable = Low.eleven-two
Unstable.twelve-two unstable = Charts.twelve-two
Unstable.thirteen-two unstable = Charts.thirteen-two
Unstable.fourteen-two unstable = Charts.fourteen-two
Unstable.fifteen-two unstable = ThirteenLow.fifteen-two
Unstable.sixteen-two unstable = ThirteenLow.sixteen-two
Unstable.five-three unstable = U.five-three
Unstable.six-three unstable = U.six-three
Unstable.seven-three unstable = U.seven-three
Unstable.eight-three unstable = U.eight-three
Unstable.nine-three unstable = U.nine-three
Unstable.ten-three unstable = U.ten-three
Unstable.eleven-three unstable = Low.eleven-three
Unstable.twelve-three unstable = Charts.twelve-three
Unstable.thirteen-three unstable = Charts.thirteen-three
Unstable.fourteen-three unstable = Charts.fourteen-three
Unstable.fifteen-three unstable = Lower.fifteen-three
Unstable.sixteen-three unstable = ThirteenLow.sixteen-three
Unstable.seven-four unstable = invGroupEquiv U.seven-four
Unstable.eight-four unstable = U.eight-four
Unstable.nine-four unstable = U.nine-four
Unstable.ten-four unstable = U.ten-four
Unstable.eleven-four unstable = U.eleven-four
Unstable.twelve-four unstable = Low.twelve-four
Unstable.thirteen-four unstable = Charts.thirteen-four
Unstable.fourteen-four unstable = Charts.fourteen-four
Unstable.fifteen-four unstable = Charts.fifteen-four
Unstable.sixteen-four unstable = Lower.sixteen-four
Unstable.seventeen-four unstable = ThirteenLow.seventeen-four
Unstable.nine-five unstable = U.nine-five
Unstable.ten-five unstable = U.ten-five
Unstable.eleven-five unstable = U.eleven-five
Unstable.twelve-five unstable = U.twelve-five
Unstable.thirteen-five unstable = Low.thirteen-five
Unstable.fourteen-five unstable = Charts.fourteen-five
Unstable.fifteen-five unstable = Charts.fifteen-five
Unstable.sixteen-five unstable = Charts.sixteen-five
Unstable.seventeen-five unstable = Lower.seventeen-five
Unstable.eighteen-five unstable = ThirteenBottomComplete.eighteen-five
Unstable.eleven-six unstable = invGroupEquiv U.eleven-six
Unstable.twelve-six unstable = U.twelve-six
Unstable.thirteen-six unstable = U.thirteen-six
Unstable.fourteen-six unstable = Low.fourteen-six
Unstable.fifteen-six unstable = Charts.fifteen-six
Unstable.sixteen-six unstable = Charts.sixteen-six
Unstable.seventeen-six unstable = Charts.seventeen-six
Unstable.eighteen-six unstable = TwelfthSummary.Integral.eighteen-six StemComplete.integral
Unstable.nineteen-six unstable = ThirteenBottomComplete.nineteen-six
Unstable.thirteen-seven unstable = U.thirteen-seven
Unstable.fourteen-seven unstable = U.fourteen-seven
Unstable.fifteen-seven unstable = Eight.fifteen-seven
Unstable.sixteen-seven unstable = Charts.sixteen-seven
Unstable.seventeen-seven unstable = Charts.seventeen-seven
Unstable.eighteen-seven unstable = Charts.eighteen-seven
Unstable.nineteen-seven unstable = Upper.nineteen-seven
Unstable.twenty-seven unstable = ThirteenOctonionic.twenty-seven
Unstable.fifteen-eight unstable = invGroupEquiv U.fifteen-eight
Unstable.sixteen-eight unstable = Eight.sixteen-eight
Unstable.seventeen-eight unstable = Charts.seventeen-eight
Unstable.eighteen-eight unstable = Charts.eighteen-eight
Unstable.nineteen-eight unstable = Charts.nineteen-eight
Unstable.twenty-eight unstable = Upper.twenty-eight
Unstable.twenty-one-eight unstable = ThirteenOctonionic.twenty-one-eight
Unstable.seventeen-nine unstable = Eight.seventeen-nine
Unstable.eighteen-nine unstable = Charts.eighteen-nine
Unstable.nineteen-nine unstable = TenthUnstable.nineteen-nine
Unstable.twenty-nine unstable = Charts.twenty-nine
Unstable.twenty-one-nine unstable = Upper.twenty-one-nine
Unstable.twenty-two-nine unstable = ThirteenComplete.twenty-two-nine
Unstable.nineteen-ten unstable = Charts.nineteen-ten
Unstable.twenty-ten unstable = TenthUnstable.twenty-ten
Unstable.twenty-one-ten unstable = Charts.twenty-one-ten
Unstable.twenty-two-ten unstable = Upper.twenty-two-ten
Unstable.twenty-three-ten unstable = ThirteenComplete.twenty-three-ten
Unstable.twenty-one-eleven unstable = TenthUnstable.twenty-one-eleven
Unstable.twenty-two-eleven unstable = Charts.twenty-two-eleven
Unstable.twenty-three-eleven unstable = Upper.twenty-three-eleven
Unstable.twenty-four-eleven unstable = ThirteenUpperCharts.twenty-four-eleven
Unstable.twenty-three-twelve unstable = Charts.twenty-three-twelve
Unstable.twenty-four-twelve unstable = Upper.twenty-four-twelve
Unstable.twenty-five-twelve unstable = ThirteenUpperCharts.twenty-five-twelve
Unstable.twenty-five-thirteen unstable = Upper.twenty-five-thirteen
Unstable.twenty-six-thirteen unstable = ThirteenUpperCharts.twenty-six-thirteen
Unstable.twenty-seven-fourteen unstable = ThirteenComplete.twenty-seven-fourteen
