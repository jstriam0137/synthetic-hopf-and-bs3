{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemComplete where

-- The twelfth diagonal and its maps, with simultaneous coordinates
-- through stem eleven from a chart of π₁₆(S⁵).
import TwelfthProducts
import TwelfthDoubling
import ElevenSpectrumCoordinates
import ElevenSpectrumEta
import TwelfthSection
import NinthCone
import NinthJames
import NinthCharts
import TwelfthBottom
import ElevenEtaComparison
import ElevenEtaIdentity
import TwelfthStable
import TwelfthReadings
import TripleColumn
import TwelfthUpperCharts
import TwelfthSummary
import VanishingLayer
import NullCharts
import MooreChoice
import ElevenJamesImage
import ElevenBinaryLift
import QuadraticFibre

module Twelve where
  open TwelfthStable public
  module Readings = TwelfthReadings.At nonzero
  module Steenrod = TripleColumn.With detected
  module Upper = TwelfthUpperCharts.At nonzero
  open Upper public using (eleven; twelve; thirteen; eleven-one; thirteen-one; suspension; james;
    twelve-first; twelve-second; coordinate; first-bit; second-generator; second-suspension;
    second-james; second-bit; marked; exponent; module WithLift)

  -- The group in degree 12 at every cutoff, including lower ones.
  all-sections = VanishingLayer.vanish 12 base
  module Comparison = VanishingLayer.At 11 base

results : TwelfthSummary.Results
TwelfthSummary.Results.nineteen-seven results = Twelve.seven
TwelfthSummary.Results.twenty-eight results = Twelve.eight
TwelfthSummary.Results.twenty-one-nine results = Twelve.nine
TwelfthSummary.Results.twenty-two-ten results = Twelve.ten
TwelfthSummary.Results.twenty-three-eleven results = Twelve.eleven
TwelfthSummary.Results.twenty-four-twelve results = Twelve.twelve
TwelfthSummary.Results.twenty-five-thirteen results = Twelve.thirteen
TwelfthSummary.Results.stable results = Twelve.stable
TwelfthSummary.Results.onto results = Twelve.Next.onto

module Choices where
  open NullCharts public
  module Moore = MooreChoice
  module James = ElevenJamesImage
  module QuadraticLift = ElevenBinaryLift
  module Fibre = QuadraticFibre


import Cubical.HITs.PropositionalTruncation as T
import ChartExtension
import ChosenCharts
import TwelfthFiveChart
import TwelfthSixChart
import TwelfthFifthImage
import TwelfthThirdTransfer
import TwelfthIntegralBottom
import JamesFillingImage
import ElevenFourthImage

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isPropIsInKer)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)

private
  subgroup : {G H K : Group₀} (f : GroupHom H K) → GroupEquiv G (kerGroup f) →
    TwelfthSummary.represents G H (isInKer f)
  subgroup {G} {H} f (e , p) = ( (λ x → fst (fst e x)) ,
    makeIsGroupHom (λ x y → cong fst (IsGroupHom.pres· p x y))) ,
    (λ {x} {y} q → sym (retEq e x) ∙ cong (invEq e)
      (Σ≡Prop (isPropIsInKer f) q) ∙ retEq e y) ,
    (λ x → snd (fst e x)) , λ y r → T.∣ invEq e (y , r) , cong fst (secEq e (y , r)) ∣₁


-- In particular, the four cyclic charts use the same earlier choices.
coordinates : ChosenCharts.All → TwelfthSummary.Coordinates
TwelfthSummary.Coordinates.fourteen-two (coordinates c) = ChosenCharts.All.fourteen-two c
TwelfthSummary.Coordinates.fifteen-three (coordinates c) = TwelfthBottom.With.fifteen-three c
TwelfthSummary.Coordinates.sixteen-four (coordinates c) = TwelfthBottom.With.sixteen-four c
TwelfthSummary.Coordinates.seventeen-five (coordinates c) =
  TwelfthFifthImage.chart (NinthCharts.from-three (ChosenCharts.All.twelve-three c))

integral : TwelfthSummary.Integral
TwelfthSummary.Integral.fourteen-two integral = T.map ChosenCharts.All.fourteen-two ChartExtension.simultaneous
TwelfthSummary.Integral.fifteen-three-split integral = TwelfthBottom.three
TwelfthSummary.Integral.fifteen-three integral = T.map TwelfthBottom.With.fifteen-three ChartExtension.simultaneous
TwelfthSummary.Integral.sixteen-four-split integral = TwelfthBottom.four
TwelfthSummary.Integral.sixteen-four integral = T.map TwelfthBottom.With.sixteen-four ChartExtension.simultaneous
TwelfthSummary.Integral.seventeen-five-split integral = TwelfthFifthImage.split
TwelfthSummary.Integral.seventeen-five integral = TwelfthFiveChart.five
TwelfthSummary.Integral.eighteen-six integral = TwelfthFiveChart.six
TwelfthSummary.Integral.suspension-kernel integral = T.map (subgroup (suspMapπ'Hom {A = S₊∙ 5} 16)) TwelfthFifthImage.kernel

module Lower where
  open TwelfthBottom public using (all; three; four; cofiber; kernel)
  module Suspension = TwelfthFifthImage
  open TwelfthFiveChart public using (equivalence; double; five; six; at-one)
  open TwelfthSixChart public using (generator)
  module Integral = TwelfthIntegralBottom
  module JamesStages = TwelfthThirdTransfer

module Fillings where
  module Quadratic = JamesFillingImage.Second
  module Cubic = JamesFillingImage.Third
  module Fourth = ElevenFourthImage


module Spectrum where
  module Eta = ElevenSpectrumEta.At
  module Coordinates = ElevenSpectrumCoordinates.At
  module Section = TwelfthSection.At
  module Doubles = TwelfthDoubling.At
  module Products = TwelfthProducts.At

module Single where
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import ChosenCharts using (C; K; _⊕_; All)

  Chart = GroupEquiv (K ⊕ C 504) (π'Gr 15 (S₊∙ 5))

  open ElevenEtaComparison public using (from-chart; section; comparison; nonzero; binary; quadratic)

  open ElevenEtaIdentity public using (identity; generator; from-nulls)

  twelfth : Chart → TwelfthSummary.Coordinates
  twelfth e = coordinates (from-chart e)

  -- The quadratic and cubic components suffice. No independent
  -- choice of a component for the Moore construction is required.
  fillings : NullCharts.Quadratic → NullCharts.Cubic → All
  fillings p q = from-chart (NullCharts.sixteen p q)

  simultaneous : T.∥ Σ[ c ∈ All ] TwelfthSummary.Coordinates ∥₁
  simultaneous = T.map (λ c → c , coordinates c) ChartExtension.simultaneous
