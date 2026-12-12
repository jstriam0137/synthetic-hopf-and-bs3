{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PrimaryAssembly where

-- From the primary coordinates to the marked candidate of order 240.
-- FromProjection combines the primary components for a projection
-- with a specified sphere fibre.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; invEq)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
open import Cubical.Functions.Embedding using (_↪_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (1π'; π'-comm)
open import StemThree.FiniteFamilyBound using (isPropBound; Bound)
open import StemSeven.PrimaryBounds public
open import StemSeven.FourthStem using (q; chart; two-cosets)
open import StemSeven.ThirdBound using (third)
open import StemSeven.SpanSpectrum using (send)
import StemSeven.FixedThird as Fixed
import StemSeven.FixedNonzero as Proof
import StemSeven.FifteenPart as Part
import StemSeven.ThirdClass as Ch
import StemSeven.StableBounds as Upper
import StemSeven.StableCandidate as Build
import StemSeven.Client as Client
import StemSeven.PowerOdd as PO
open import StemSeven.MooreJamesNinth public using () renaming (vanish to degree-nine-zero)
open import StemSeven.PrimaryMarkers public using (TwoChart; ThreeChart)
import StemSeven.PrimaryMarkers as Marks
open import StemSeven.StableSplit using (Period; along)
import StemSeven.BinaryPeriod as B
import StemSeven.MooreLow as M
import StemSeven.CompactSplit as Split
import StemSeven.FifthPrimitive as Obstruction
import StemSeven.ProjectiveTenLift as LiftTen
import StemSeven.EulerSection as EulerMap
import StemSeven.ThreeResidues as Residues
import StemSeven.HopfFiveTest as Test
import StemSeven.FiveTop as Top
open import Cubical.HITs.Sn using (S₊∙)
open import StemSeven.BinaryColumns public using (Fifth; Sixth)
import StemSeven.BinaryColumns as BC
import StemSeven.PairPeriod as PP
import StemSeven.BinarySummary as BA
import StemSeven.CartanMixed as CMix
import StemSeven.TwoLowerStems as TLS
import StemSeven.SquareTests as Squares
import StemSeven.LowerRims as Rims
import StemSeven.HopfFiveNormalized as FiveN
import StemSeven.FiveThom as FiveT
import StemSeven.PrimitiveTen as Ten
import StemSeven.CubeProduct as Mixed
import StemSeven.BoundaryDetection as Detection
import StemSeven.CartanFormula as Formula
import StemSeven.CartanHigher as Higher
import StemSeven.CartanCoefficient as Coefficient
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.DoubleHalves public using (Halves; Close)
import StemSeven.AdemBoundary as Proof₃
import StemSeven.CartanAdem as SignedLaw
import StemSeven.OddAnnihilator as Ex
import StemSeven.OddSpectrum as Spectrum
import StemSeven.PairPeriod as Pair
import StemSeven.DoubleHalves as DH
import StemSeven.SixCupTest as CupSix
import StemSeven.SixParity as ParitySix
import StemSeven.SixCupSphere as SphereSix
import StemSeven.NoOneSix as NoHopf
import StemSeven.SixSplit as Six
import StemSeven.OddCriterion as U
import StemSeven.OddUnit as Unit
open import StemSeven.FifthStem public using (fifth-stem; postcompose)
open import StemSeven.RimVanishing public using (split; vanishes; singleton)

module Signs = PO.On
module Choice = Fixed.On q chart eta-onto

α₃ : fst S
α₃ = Choice.element

abstract
  α₃-period : pos 3 ℤ[ S ]· α₃ ≡ 1π' 10
  α₃-period = Choice.period lower-period
  α₃-nonzero : ¬ α₃ ≡ 1π' 10
  α₃-nonzero = Proof.For.nonzero q chart eta-onto third lower-period

module Mark = Ch.On α₃ α₃-period α₃-nonzero
odd-low : OddThree
odd-low = complete-odd α₃ α₃-period α₃-nonzero

module LowOdd = Part.On odd-low
module FifteenLow = LowOdd.Part (LowOdd.size nine (five-low 0))

low-3 : GroupEquiv (ℤGroup/ 3) (Low.group 9)
low-3 = Mark.low nine

low-3-one : fst (fst (fst low-3) (1 , tt)) ≡ α₃
low-3-one = Mark.low-one nine

low-15 : GroupEquiv (ℤGroup/ 15) (Low.group 15)
low-15 = FifteenLow.chart

low-15-one : fst (fst (fst low-15) (1 , tt)) ≡ fst odd-low
low-15-one = FifteenLow.at-one

full-low : isContr (fst (Low.group 2)) → Fifteen
full-low c = LowOdd.full (Source.small c nine)

ρ : fst K
ρ = fst send α₃

Both = Binary × Nonzero

module FifthAtThree = Obstruction
module IntegralLift = LiftTen
module EulerClass = EulerMap
module ModuloThree = Residues.For
module FiveTest = Test.On

small-five : B.NineFive
small-five = M.On.nine-five q chart eta-onto

abstract
  period-120 : Period S 120
  period-120 = B.bound small-five

  split-low : Split.Source
  split-low = Split.source small-five low-15

module FiveBundle = FiveT.Bundle
module CartanOnLines = Formula.Cartan
module CartanOnSphere = Higher.On
module LocalStems = TLS.On q chart
module LowerTests = Squares
module MixedProduct = Mixed
module AdditiveTen = Ten
module ModThreeTest = Detection
CompositeTest = Detection.Test
abstract
  composite-boundary : CompositeTest → Nonzero
  composite-boundary = Detection.detect

module SignedPower = SignedLaw.On
module SixthSquare = CupSix
module SixthParity = ParitySix
module SixthTest = SphereSix.On
abstract
  james-nonzero : Nonzero
  james-nonzero = Proof₃.detected

  adem-law : PowerIdentity
  adem-law = Proof₃.identity

module SixSphere = Six
module ResidueTest = Unit
abstract
  hopf-six-even : SixthParity.Even
  hopf-six-even = NoHopf.parity

  lower-six : TLS.Six
  lower-six = NoHopf.six

  both-lower : TLS.Eight → TLS.Nine → TLS.Four → TLS.Five → Fifth × Sixth
  both-lower a b c d = LocalStems.both fourth-stem a b c d lower-six

module FromProjection (h : Projection) (s : SphereFibre h) where
  open Bounds h s public renaming (generator to conditional-generator)

  -- The explicit odd classes and a candidate generator

  witness : Class₃
  witness = Mark.stable kernel

  module Charts = Mark.Charts kernel
  module Explicit = Build.On period σ divides-sixteen witness z five-kills five-nonzero
  open Explicit public using (candidate; powers; divides; apart)

  formula : candidate ≡ (pos 225 ℤ[ K ]· σ) SS.· (ρ SS.· z)
  formula = refl

  power-law : (i : Fin 240) → fst powers i ≡ pos (fst i) ℤ[ K ]· candidate
  power-law i = refl

  abstract
    stable-3 : Nonzero → GroupEquiv (ℤGroup/ 3) (Stable.group 9)
    stable-3 n = Charts.spectrum (stable-three n)

    stable-3-one : (n : Nonzero) → fst (fst (fst (stable-3 n)) (1 , tt)) ≡ ρ
    stable-3-one n = Charts.spectrum-one (stable-three n)

    up-to-240 : Binary → Nonzero → Bound 240 (fst K)
    up-to-240 b n = Upper.stable-size decomposition b (stable-three n)

    at-candidate : Binary → Nonzero → AtOne K candidate
    at-candidate b n = Explicit.chart (up-to-240 b n)

    chart-240 : Binary → Nonzero → StableStem
    chart-240 b n = fst (at-candidate b n)

    from-local-tests : EightTest → PowerIdentity → StableStem
    from-local-tests u p = from-eight u (power-boundary p) witness

    upper-iff : Bound 240 (fst K) ≃ (Binary × Nonzero)
    upper-iff = propBiimpl→Equiv (isPropBound 240 _) (isProp× (isPropBound 16 _) (isProp¬ _))
      (λ b → fst two-tests T.∣ fst (Explicit.chart b) ∣₁)
      (λ { (b , n) → up-to-240 b n })

    specified-iff : AtOne K σ ≃ ((Binary × Nonzero) × OddTests K σ)
    specified-iff = propBiimpl→Equiv (Client.unique K σ)
      (isProp× (isProp× (isPropBound 16 _) (isProp¬ _)) (isProp× (isProp¬ _) (isProp¬ _)))
      (λ e → let (b , t) , p = fst marked-iff e in (b , boundary t) , p)
      (λ { ((b , n) , p) → marked ((b , stable-three n) , p) })

  -- Primary coordinates of the candidate
  open Marks.Charts σ period divides-sixteen refined Nonzero (isProp¬ _) boundary stable-3 public
  open Marks.Marked h s candidate divides Both (isProp× (isPropBound 16 _) (isProp¬ _))
    (fst two-tests) (λ { (b , n) → at-candidate b n }) public

  -- Shorter periods from the fifth power
  module FifthOnCone = Top.On h s
  module ConeTest = Test.On h
  module Short = Split.On small-five times-48
  abstract
    period-5760 : Period K 5760
    period-5760 = Short.stable

    split-stable : Split.Target
    split-stable = Short.split (five-stable 0)

    specified-from-cone : Both → (¬ pos 80 ℤ[ K ]· σ ≡ SS.1g) → ConeTest.Witness → AtOne K σ
    specified-from-cone (b , n) t w = marked ((b , stable-three n) , t , ConeTest.stable-at-five w)

  -- The James boundary and the binary estimate
  module Normalized = FiveN.On h s
  module Estimate = BA.On S G K C.Q (π'-comm 14 {A = S₊∙ 9}) bridge E
    C.project C.kernel at-two kernel times-48
  module Sizes = Estimate.With split-stable

  abstract
    from-composite : Binary → CompositeTest → AtOne K candidate
    from-composite b t = at-candidate b (composite-boundary t)

  module Lower (five : Fifth) (six : Sixth) where
    private
      sm = BC.size small-five fourth-stem five six
      exp = PP.period small-five fourth-stem five six
    abstract
      period-60 : Period S 60
      period-60 = Estimate.low exp
      period-1440 : Period K 1440
      period-1440 = Estimate.stable exp
      two-bound : Bound 64 (fst (Stable.group 128))
      two-bound = Estimate.binary-full 4 sm
      all-bound : Bound 2880 (fst K)
      all-bound = Sizes.all sm stable-9
      sharp-three : Nonzero → Bound 960 (fst K)
      sharp-three n = Sizes.with-three sm (stable-three n)

  -- The odd factors and the remaining two-primary condition
  module Transfer = Spectrum.On q chart h s fourth-stem (two-cosets james-nonzero)
    period-120 (times-16 james-nonzero)
  module OddPart = Transfer.With low-15
  module AllOdd = Ex.For K Transfer.stable
  module HalfTest = DH.For h s

  abstract
    period-1920 : Period K 1920
    period-1920 = Transfer.stable

    odd-split : Spectrum.Target
    odd-split = OddPart.split

    three-primary : ThreeChart
    three-primary = stable-3 james-nonzero

    three-one : fst (fst (fst three-primary) (1 , tt)) ≡ ρ
    three-one = stable-3-one james-nonzero

    upper : Binary → Bound 240 (fst K)
    upper b = up-to-240 b james-nonzero

    cyclic : Binary → AtOne K candidate
    cyclic b = at-candidate b james-nonzero

    group-iff : T.∥ StableStem ∥₁ ≃ Binary
    group-iff = propBiimpl→Equiv T.squash₁ (isPropBound 16 _)
      (λ e → fst (fst two-tests e)) (λ b → T.∣ fst (cyclic b) ∣₁)

    binary-iff : Binary ≃ (Halves × Close h)
    binary-iff = propBiimpl→Equiv (isPropBound 16 _)
      (isProp× (isPropΠ λ _ → T.squash₁) (GroupStr.is-set (snd G) _ _))
      (λ b → HalfTest.necessary (fst (cyclic b)) (annihilator b (stable-three james-nonzero)))
      (λ p → HalfTest.sufficient Transfer.high (fst p) (snd p))

    from-halves : Halves → Close h → AtOne K candidate
    from-halves r c = cyclic (HalfTest.sufficient Transfer.high r c)

    from-skeleton : EightTest → AtOne K candidate
    from-skeleton t = cyclic (at-2 (invEq eight-iff t))

    original : Binary → OddTests K σ → AtOne K σ
    original b t = marked ((b , stable-three james-nonzero) , t)

    from-cone : Binary → (¬ pos 80 ℤ[ K ]· σ ≡ SS.1g) → ConeTest.Witness → AtOne K σ
    from-cone b = specified-from-cone (b , james-nonzero)

    fibre : Binary → FibreCalculation
    fibre b = fibre-chart (b , james-nonzero)

  module WithLower (five : Fifth) (six : Sixth) where
    abstract
      period-480 : Period K 480
      period-480 = along bridge 480 (Ex.shorter E (Pair.period small-five fourth-stem five six)
        (times-16 james-nonzero))

      bound-960 : Bound 960 (fst K)
      bound-960 = Lower.sharp-three five six james-nonzero

  -- The residue of the projection modulo 15
  module NormalOdd = U.On K (λ n → snd (Stable.scale n)) period-1920 candidate divides OddPart.fifteen
  module Residue = NormalOdd.R

  hopf-residue : Fin 15
  hopf-residue = Residue.residue σ

  open Residue public using () renaming (one to candidate-one)

  module Named = NormalOdd.Character σ (AtOne K σ) Binary (Client.unique K σ)
    (isPropBound 16 _) (λ w → fst (fst (fst marked-iff w))) (λ w → snd (fst marked-iff w))
    (λ b → annihilator b (stable-three james-nonzero) σ) original
  open Named public using () renaming (criterion to original-iff)

  module LowerBounds (a : TLS.Eight) (b : TLS.Nine) (c : TLS.Four) (d : TLS.Five) where
    private
      p = both-lower a b c d
    open WithLower (fst p) (snd p) public using (period-480; bound-960)
    open Lower (fst p) (snd p) public using (period-60; two-bound)

  -- The sharp upper bound and the group equivalence
  abstract
    binary-bound : Binary
    binary-bound = Estimate.binary 1 singleton

    cardinal-bound : Bound 240 (fst K)
    cardinal-bound = upper binary-bound

    period-240 : Period K 240
    period-240 = annihilator binary-bound (stable-three james-nonzero)

    generator : AtOne K candidate
    generator = cyclic binary-bound

    seventh-stem : StableStem
    seventh-stem = fst generator

    seventh-one : fst (fst seventh-stem) (1 , tt) ≡ candidate
    seventh-one = snd generator

    sphere-nine : Stem
    sphere-nine = at-nine (binary-bound , james-nonzero)

    sphere-seven : FibreCalculation
    sphere-seven = fibre-chart (binary-bound , james-nonzero)

    sphere-seven-one : fst (fst sphere-seven) (1 , tt) ≡ Fibre.element
    sphere-seven-one = fibre-one (binary-bound , james-nonzero)

    specified-projection : AtOne K σ ≃ Residue.Pass σ
    specified-projection = propBiimpl→Equiv (Client.unique K σ) (Residue.proposition σ)
      (λ w → snd (fst original-iff w))
      (λ u → invEq original-iff (binary-bound , u))
