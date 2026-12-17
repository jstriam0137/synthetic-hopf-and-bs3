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
import UnstableClient as U
import LowClassification as Low
import EighthClassification as Eight
import MuClassification as Mu
import FiveClassification as Five
import SixClassification as Six
import SevenClassification as Seven
import HopfCoordinates as Hopf
import NineClassification as Nine
import HigherStems as H

private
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
StableStems.two stable = U.second-stem
StableStems.three stable = U.third-stem
StableStems.four stable = U.fourth-stem
StableStems.five stable = U.fifth-stem
StableStems.six stable = U.sixth-stem
StableStems.seven stable = U.seventh-stem
StableStems.eight stable = Eight.eighth-stem
StableStems.nine stable = Nine.classified
StableStems.ten stable = H.Ten.stable
StableStems.eleven stable = H.Eleven.Stable.cyclic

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
Unstable.twelve-two unstable = Mu.twelve-two
Unstable.thirteen-two unstable = H.UnstableTen.thirteen-two
Unstable.fourteen-two unstable = H.UnstableTwelve.fourteen-two
Unstable.five-three unstable = U.five-three
Unstable.six-three unstable = U.six-three
Unstable.seven-three unstable = U.seven-three
Unstable.eight-three unstable = U.eight-three
Unstable.nine-three unstable = U.nine-three
Unstable.ten-three unstable = U.ten-three
Unstable.eleven-three unstable = Low.eleven-three
Unstable.twelve-three unstable = Mu.twelve-three
Unstable.thirteen-three unstable = H.UnstableTen.thirteen-three
Unstable.fourteen-three unstable = H.UnstableEleven.fourteen-three
Unstable.seven-four unstable = invGroupEquiv U.seven-four
Unstable.eight-four unstable = U.eight-four
Unstable.nine-four unstable = U.nine-four
Unstable.ten-four unstable = U.ten-four
Unstable.eleven-four unstable = U.eleven-four
Unstable.twelve-four unstable = Low.twelve-four
Unstable.thirteen-four unstable = Mu.thirteen-four
Unstable.fourteen-four unstable = H.UnstableTen.fourteen-four
Unstable.fifteen-four unstable = H.UnstableEleven.fifteen-four
Unstable.nine-five unstable = U.nine-five
Unstable.ten-five unstable = U.ten-five
Unstable.eleven-five unstable = U.eleven-five
Unstable.twelve-five unstable = U.twelve-five
Unstable.thirteen-five unstable = Low.thirteen-five
Unstable.fourteen-five unstable = Five.fourteen-five
Unstable.fifteen-five unstable = H.UnstableTen.five
Unstable.sixteen-five unstable = H.UnstableEleven.sixteen-five
Unstable.eleven-six unstable = invGroupEquiv U.eleven-six
Unstable.twelve-six unstable = U.twelve-six
Unstable.thirteen-six unstable = U.thirteen-six
Unstable.fourteen-six unstable = Low.fourteen-six
Unstable.fifteen-six unstable = Six.fifteen-six
Unstable.sixteen-six unstable = H.UnstableTen.six
Unstable.seventeen-six unstable = H.UnstableEleven.seventeen-six
Unstable.thirteen-seven unstable = U.thirteen-seven
Unstable.fourteen-seven unstable = U.fourteen-seven
Unstable.fifteen-seven unstable = Eight.fifteen-seven
Unstable.sixteen-seven unstable = Seven.sixteen-seven
Unstable.seventeen-seven unstable = H.UnstableTen.seventeen-seven
Unstable.eighteen-seven unstable = H.UnstableEleven.eighteen-seven
Unstable.fifteen-eight unstable = invGroupEquiv U.fifteen-eight
Unstable.sixteen-eight unstable = Eight.sixteen-eight
Unstable.seventeen-eight unstable = Hopf.seventeen-eight
Unstable.eighteen-eight unstable = H.UnstableTen.eighteen-eight
Unstable.nineteen-eight unstable = H.UnstableEleven.nineteen-eight
Unstable.seventeen-nine unstable = Eight.seventeen-nine
Unstable.eighteen-nine unstable = Hopf.eighteen-nine
Unstable.nineteen-nine unstable = H.UnstableTen.nineteen-nine
Unstable.twenty-nine unstable = H.UnstableEleven.twenty-nine
Unstable.nineteen-ten unstable = Nine.Coordinates.nineteen-ten
Unstable.twenty-ten unstable = H.UnstableTen.twenty-ten
Unstable.twenty-one-ten unstable = H.UnstableEleven.twenty-one-ten
Unstable.twenty-one-eleven unstable = H.UnstableTen.twenty-one-eleven
Unstable.twenty-two-eleven unstable = H.UnstableEleven.twenty-two-eleven
Unstable.twenty-three-twelve unstable = H.UnstableEleven.twenty-three-twelve
