{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems where

-- The two stable stems, a common truncation and the unstable charts.
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; invGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import UnstableClient using (hopf)
import NextTargets
import SphereThroughEleven
import TenthComplete
import ElevenComplete
import ElevenAtTwo as E
import CriticalTwelve
import ThirteenThree
import ElevenUnstable
import ElevenIntegral
import ElevenFive
import SixthSplitting

-- The two intermediate criteria and the comparison at cutoff ten
-- can also be used independently of the final classification.
import TenthResults
import ElevenDoubleSuspension
import SphereThroughTen

module Spectrum where
  open SphereThroughEleven public
module Ten where
  open TenthComplete public
module Eleven where
  open ElevenComplete public

module UnstableTen where
  open Ten.Lower public
  open ThirteenThree public using (thirteen-three)

  -- The complex Hopf fibration preserves the degree. The quaternionic
  -- splitting raises it by one and adds π₁₄(S⁷) on the first axis.
  abstract
    thirteen-two : T.∥ GroupEquiv R (π'Gr 12 (S₊∙ 2)) ∥₁
    thirteen-two = T.map (λ e → compGroupEquiv e (hopf 10)) thirteen-three

    fourteen-four : T.∥ GroupEquiv (DirProd (ℤGroup/ 120) R) (π'Gr 13 (S₊∙ 4)) ∥₁
    fourteen-four = T.map (λ e → compGroupEquiv
      (GroupEquivDirProd idGroupEquiv e) NextTargets.fourteen-four) thirteen-three

module UnstableEleven where
  open ElevenUnstable public using (fourteen-three; fifteen-four)

  module Five where
    open ElevenFive public
  module Six where
    open SixthSplitting public
  module Critical where
    open CriticalTwelve public

  sixteen-five : T.∥ GroupEquiv Five.Factors (π'Gr 15 (S₊∙ 5)) ∥₁
  sixteen-five = Five.classified

  seventeen-six : T.∥ GroupEquiv Six.Factors (π'Gr 16 (S₊∙ 6)) ∥₁
  seventeen-six = Six.classified

  F = ℤGroup/ 504
  P = DirProd (ℤGroup/ 2) F

  -- Use the same stable generator in all six charts. On S⁹ the
  -- first axis is [ι₉,ι₉]ν₁₇. On S¹² it is the oriented square.
  module With (d : Eleven.Candidate) (w : Eleven.Root) where
    private
      stable = Eleven.chart d w
      axes : GroupEquiv P E.Source
      axes = GroupEquivDirProd idGroupEquiv stable

    seven : GroupEquiv P (π'Gr 17 (S₊∙ 7))
    seven = compGroupEquiv axes E.seven

    eight : GroupEquiv P (π'Gr 18 (S₊∙ 8))
    eight = compGroupEquiv axes E.eight

    nine : GroupEquiv P (π'Gr 19 (S₊∙ 9))
    nine = compGroupEquiv axes E.nine

    ten : GroupEquiv F (π'Gr 20 (S₊∙ 10))
    ten = compGroupEquiv stable (invGroupEquiv E.ten)

    eleven : GroupEquiv F (π'Gr 21 (S₊∙ 11))
    eleven = compGroupEquiv stable (invGroupEquiv E.eleven)

    twelve : GroupEquiv Critical.Factors (π'Gr 22 (S₊∙ 12))
    twelve = Critical.chart d w

  private
    choose : {X : Set} → (Eleven.Candidate → Eleven.Root → X) → T.∥ X ∥₁
    choose f = T.rec T.squash₁ (λ d → T.map (f d) Eleven.roots) Eleven.exists

  abstract
    eighteen-seven : T.∥ GroupEquiv P (π'Gr 17 (S₊∙ 7)) ∥₁
    eighteen-seven = choose With.seven

    nineteen-eight : T.∥ GroupEquiv P (π'Gr 18 (S₊∙ 8)) ∥₁
    nineteen-eight = choose With.eight

    twenty-nine : T.∥ GroupEquiv P (π'Gr 19 (S₊∙ 9)) ∥₁
    twenty-nine = choose With.nine

    twenty-one-ten : T.∥ GroupEquiv F (π'Gr 20 (S₊∙ 10)) ∥₁
    twenty-one-ten = choose With.ten

    twenty-two-eleven : T.∥ GroupEquiv F (π'Gr 21 (S₊∙ 11)) ∥₁
    twenty-two-eleven = choose With.eleven

    twenty-three-twelve : T.∥ GroupEquiv Critical.Factors (π'Gr 22 (S₊∙ 12)) ∥₁
    twenty-three-twelve = Critical.classified

-- The first consequence on the following diagonal.
module UnstableTwelve where
  fourteen-two : T.∥ GroupEquiv ElevenIntegral.Three (π'Gr 13 (S₊∙ 2)) ∥₁
  fourteen-two = T.map (λ e → compGroupEquiv e (hopf 11)) UnstableEleven.fourteen-three
