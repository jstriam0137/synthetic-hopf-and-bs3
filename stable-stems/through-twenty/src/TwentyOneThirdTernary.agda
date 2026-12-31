{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyOneThirdTernary where

-- There is no three-primary torsion in π₂₄(S³) or π₂₃(S²).
-- On S⁴ the unique summand is the image of the marked class on S⁷.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemSeven.FourthStem using () renaming (q to hopf; chart to bundle)
open import SuspensionComposition using (module Post)
open import ThirteenLow using (module Hopf)
open import ChosenCharts using (C; K)
open import PeriodCharts using (along; both; period)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Divisible; Killed)
open import PrimaryVanishing using (Free)
open import PrimeTransfer using (module Along)
open import ThirdCubicTwentyThree using (Low; High; read; G; module At)
open import SeventeenFifthMarked using (twenty-two-five)
open import EighteenSevenEightMarked using (module Ternary)
open import EighteenThirdBottom using (module Bottom)
import StemSeven.JamesCoordinates as Coordinates
import AdjoinedSphereAction
import OddJamesSuspension
import EighteenSeventhAtThree
import EighteenFiveSixIntegral
import EighteenFifthAtThree
import EighteenFifthDouble
import AlphaFourBracket
import ThirdSquare
import PrimaryVanishing
import ThirdCubicInvariant
import ThirdSphereExponent
import BoundedDivision
import SeventeenSeven
import TwentyLowTernary
open IsGroupHom

private
  module J = Coordinates.On hopf bundle 23
  module With (g : S₊∙ 5 →∙ Ω (S₊∙ 3)) where
    module M = AdjoinedSphereAction.At 4 1 g
    module P = Post 23 5 2 M.v
    f = compGroupHom (π'∘∙Hom 22 g) read

    abstract
      zero : (x : fst High) → Period 3 High x → isInKer f x
      zero x p = J.injective _ (cong (fst J.∂)
        (cong (fst J.E) (M.On.formula 22 x) ∙ P.natural 1 (fst (M.On.E 22) x)
          ∙ cong (fst (π'∘∙Hom 24 (SuspensionComposition.raise 5 2 1 M.v))) (EighteenFifthDouble.kills x p)
          ∙ pres1 (snd (π'∘∙Hom 24 (SuspensionComposition.raise 5 2 1 M.v)))) ∙ pres1 (snd J.∂))

  abstract
    low : Killed 4 Low
    low = along 4 twenty-two-five (both {C 4} {K} 4 (period 3 1)
      (both {C 2} {C 2} 4 (period 1 2) (period 1 2)))

    high : Killed 24 High
    high = EighteenFiveSixIntegral.Given.five EighteenFifthAtThree.reduced

  module Given (c : ThirdSquare.Good) where
    open AlphaFourBracket.Given (ThirdSquare.Good.a c) using (g)
    abstract
      result : Divisible 3 G
      result x = T.rec T.squash₁ (λ { (h , a) →
        At.result low high SeventeenSeven.At.exponent g (Bottom.prime c) (With.zero g) h a x })
        ThirdCubicInvariant.exists

abstract
  divide : Divisible 3 G
  divide x = T.rec T.squash₁ (λ c → Given.result c x) ThirdSquare.exists

  three : Free 3 G
  three x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel 3 G divide d k x t })
    (ThirdSphereExponent.At.exponent 20)

  two : Free 3 (π'Gr 22 (S₊∙ 2))
  two = PrimaryVanishing.At.via 3 (Hopf.chart 20) TwentyLowTernary.three

module Four where
  module Q = OddJamesSuspension.At 0 3 (inverse 3 2 2 1 refl) 20
  module Primary = Torsion Q.Target Q.comm 3
  module Step = Along 3 Q.high-comm Q.comm Q.axis (Q.divide-axis three) EighteenSeventhAtThree.reduced
  open Step public using (reduce) renaming (target to reduced)
  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv Ternary.chart Step.equivalence
  generator = fst Q.axis Ternary.value
  abstract
    marked : fst (fst (fst chart) fone) ≡ generator
    marked = cong (fst Q.axis) Ternary.at-one

twenty-five-four : GroupEquiv (C 3) Four.Primary.group
twenty-five-four = Four.chart
