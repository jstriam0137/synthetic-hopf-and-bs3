{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PrimaryBounds where

-- Bounds for the seventh stem at two and three. The first section is
-- independent of a projection. Bounds then fixes a projection and a fibre
-- equivalence once, through the construction of the lower bound.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemSeven.FivePrimaryDecomposition public
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.LocalTests public using (Binary; Ternary; Class₃; Conditions₃)
open import StemSeven.MooreReadout public using (TowerTest)
open import StemSeven.MooreGeometry public using (Geometry)
open import StemSeven.ThirdBound using (third)
import StemSeven.PointedPowerTest as PointedOperation
import StemSeven.ReducedPowerTest as Test
import StemSeven.MooreReadout as Readout
import StemSeven.MooreGeometry as GeometryInput
import StemSeven.LowBounds as LowTests
import StemSeven.StableBounds as Upper
import StemSeven.LocalTests as Tests
import StemSeven.BinaryTest as BinaryInput
import StemSeven.FiveResidue as Residue
import StemSeven.MooreJames as James
import StemSeven.ReducedPowerDetection as Detect
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.JamesNine public using (tower; module Final)
open import StemSeven.JamesChain public using (stages)
import StemSeven.MooreReadout as Read
import StemSeven.MooreJamesOrder as Integral
import StemSeven.SmallKernel as Small
import Cubical.Homotopy.Group.Base
import Cubical.HITs.Sn
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import StemSeven.StableSplit using (Period)
import StemSeven.ShorterPeriod as P
import StemSeven.NineStableBound as B
import StemSeven.JamesEight as Eight
import StemSeven.MooreJamesMiddle as Middle
open import Cubical.Functions.Embedding using (_↪_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemSeven.DetectedThird using (Seed)
import StemSeven.ThirdWitness as W
import StemSeven.DoubleThree as Up
import StemSeven.LowerThird as L
import StemSeven.ThirdClass as Ch
import StemSeven.QuotientThree as Q3
import StemSeven.SecondPower as Op

module PowerDetection = Detect.For
JamesTest = James.Test
module Source = LowTests.On S (π'-comm 8 {A = S₊∙ 3}) LowerExponent.exponent (five-low 0)
module Image = Source.Image E
FourTest = Image.Kills 4
NineTest = Bound 3 (fst (Low.group 9))
FibreLaw = T.∥ Σ[ u ∈ Test.ThreeLaw ] PointedOperation.On.FibreLaw u ∥₁

abstract
  via-operation : FibreLaw → Nonzero
  via-operation w = Test.nonzero (T.map (λ { (u , law) → u , PointedOperation.On.to-null u law }) w)

  via-tower : TowerTest → NineTest
  via-tower t = Readout.nine (Readout.image q chart eta-onto third t)

  via-james : JamesTest → NineTest
  via-james t = via-tower (James.solve t)

  via-geometry : T.∥ Geometry ∥₁ → NineTest
  via-geometry w = via-tower (GeometryInput.reduce w)

module DegreeTen = Integral

abstract
  low-image : Read.Image
  low-image = Read.image q chart eta-onto third tower

  nine : NineTest
  nine = Read.nine low-image

  twenty-seven : Bound 3 (fst (Low.group 27))
  twenty-seven = Read.twenty-seven low-image

  shorten : (x : fst S) → pos 9 ℤ[ S ]· x ≡ GroupStr.1g (snd S) →
    pos 3 ℤ[ S ]· x ≡ GroupStr.1g (snd S)
  shorten = Small.On.third S (Cubical.Homotopy.Group.Base.π'-comm 8
    {A = Cubical.HITs.Sn.S₊∙ 3}) nine

module MiddleCohomology = Middle
EightTest = Eight.Test E

abstract
  lower-period : Period S 15360
  lower-period = P.low S LowerExponent.exponent shorten

  eight-iff : FourTest ≃ EightTest
  eight-iff = propBiimpl→Equiv
    (isPropΠ λ _ → isPropΠ λ _ → GroupStr.is-set (snd G) _ _)
    T.squash₁ (Eight.necessary E) (Eight.reduce E)

PowerIdentity = Op.Test
module Operation = Op.On
LowClass = L.Class

seed : Seed
seed = Up.raise W.element W.period W.nonzero

abstract
  low-three : T.∥ LowClass ∥₁
  low-three = L.witness lower-period seed

  low-chart : T.∥ GroupEquiv (ℤGroup/ 3) (Low.group 9) ∥₁
  low-chart = T.map (λ { (a , p , nz) → Ch.On.low a p nz nine }) low-three

  odd-class : T.∥ OddThree ∥₁
  odd-class = T.map (λ { (a , p , nz) → complete-odd a p nz }) low-three

  power-boundary : PowerIdentity → Nonzero
  power-boundary = Op.nonzero

module Bounds (h : Projection) (s : SphereFibre h) where

  -- Small kernels at two and three
  open Primary h s public
  module ModFive = Residue.On K (Stable.scale 5) (λ _ → refl) Primes.project
    Primes.lands Primes.fixes (five-stable 0)
  module Local = Tests.From decomposition Primes.stable-period σ one-twenty z five-kills five-nonzero
  open Local public using (abstract-iff; sufficient; marked-iff; marked; annihilator; module Bounded)

  abstract
    size : Binary → Ternary → Size
    size = Upper.size decomposition
    at-2 : FourTest → Binary
    at-2 = BinaryInput.binary E C.project C.kernel LowerExponent.exponent kernel at-two

    at-3 : Nonzero → NineTest → Ternary
    at-3 n = group-equiv-bound (odd-torsion n 4)

    small-image : FourTest → NineTest → ImageSmall
    small-image = Image.from-four kernel

    from-local : FourTest → NineTest → Nonzero → Class₃ → StableStem
    from-local u v n = sufficient (at-2 u) (at-3 n v)

    from-geometry : FourTest → T.∥ Geometry ∥₁ → FibreLaw → Class₃ → StableStem
    from-geometry u v n = from-local u (via-geometry v) (via-operation n)

    specified-local : FourTest → NineTest → Nonzero → OddTests K σ → AtOne K σ
    specified-local u v n tests = marked ((at-2 u , at-3 n v) , tests)

  Component₅ = ¬ fst ModFive.character σ ≡ GroupStr.1g (snd (ℤGroup/ 5))

  abstract
    at-five : Component₅ → ¬ pos 48 ℤ[ K ]· σ ≡ SS.1g
    at-five = ModFive.detects σ

    necessary-five : Binary → Ternary → (¬ pos 48 ℤ[ K ]· σ ≡ SS.1g) → Component₅
    necessary-five b t = ModFive.complete σ (annihilator b t σ)

    from-james : FourTest → JamesTest → FibreLaw → Class₃ → StableStem
    from-james u v n = from-local u (via-james v) (via-operation n)

    generator-from-james : FourTest → JamesTest → FibreLaw →
      (¬ pos 80 ℤ[ K ]· σ ≡ SS.1g) → Component₅ → AtOne K σ
    generator-from-james u v n a b =
      specified-local u (via-james v) (via-operation n) (a , at-five b)

  -- The tower test and the image of the degree-ten group

  abstract
    stable-three : Nonzero → Ternary
    stable-three nz = at-3 nz nine

    stable-image : FourTest → ImageSmall
    stable-image u = small-image u nine

    from-four : FourTest → Nonzero → Class₃ → StableStem
    from-four u = from-local u nine

    from-fibre : FourTest → FibreLaw → Class₃ → StableStem
    from-fibre u p = from-four u (via-operation p)

    marked-from-four : FourTest → Nonzero → OddTests K σ → AtOne K σ
    marked-from-four u = specified-local u nine

    marked-from-fibre : FourTest → FibreLaw →
      (¬ pos 80 ℤ[ K ]· σ ≡ SS.1g) → Component₅ → AtOne K σ
    marked-from-fibre u p a b = marked-from-four u (via-operation p) (a , at-five b)

  -- Reducing the exponent and bounding the three-primary subgroup
  module Refined = P.On S G K (π'-comm 14 {A = S₊∙ 9}) bridge E lower-period times-48
  private
    module A = B.On S G K C.Q (π'-comm 8 {A = S₊∙ 3}) (π'-comm 14 {A = S₊∙ 9})
      bridge E C.project kernel C.kernel twenty-seven at-three

  refined : Refined.Full 9
  refined = Refined.split decomposition

  abstract
    period : Period K 737280
    period = Refined.stable

    stable-27 : Bound 9 (fst (Stable.group 27))
    stable-27 = A.stable

    stable-9 : Bound 9 (fst (Stable.group 9))
    stable-9 = Refined.bounded stable-27 0

    all-threes : (n : ℕ) → Bound 9 (fst (Stable.group (3 ^ suc (suc n))))
    all-threes = Refined.bounded stable-27

    exponent-nine : (n : ℕ) (x : fst K) → pos (3 ^ suc (suc n)) ℤ[ K ]· x ≡ SS.1g →
      pos 9 ℤ[ K ]· x ≡ SS.1g
    exponent-nine = Refined.killed

    binary-720 : Binary → Bound 720 (fst K)
    binary-720 b = group-equiv-bound refined
      (Upper.pair (fin-bound 5) (Upper.pair stable-9 (Upper.binary b)))

    from-eight : EightTest → Nonzero → Class₃ → StableStem
    from-eight u = from-four (Eight.reduce E u)

    marked-from-eight : EightTest → Nonzero → OddTests K σ → AtOne K σ
    marked-from-eight u = marked-from-four (Eight.reduce E u)

  -- An order-three class and the lower bound of 240
  abstract
    three-class : T.∥ Class₃ ∥₁
    three-class = T.map (λ { (a , p , nz) → Ch.On.stable a p nz kernel }) low-three

    lower : T.∥ Fin 240 ↪ fst K ∥₁
    lower = T.map (λ { (a , p , nz) → lower-240 a p nz }) low-three

    boundary : Ternary → Nonzero
    boundary b = T.rec (isProp¬ _) (λ { (a , p , nz) →
      invEq torsion-iff (Q3.no-three kernel Refined.high a p nz b) }) low-three

    three-iff : Ternary ≃ Nonzero
    three-iff = propBiimpl→Equiv (isPropBound 3 _) (isProp¬ _) boundary stable-three

    three-chart : Nonzero → T.∥ GroupEquiv (ℤGroup/ 3) (Stable.group 9) ∥₁
    three-chart n = T.map (λ { (a , p , nz) →
      Ch.On.Charts.spectrum a p nz kernel (stable-three n) }) low-three

    compute : Binary → Nonzero → T.∥ StableStem ∥₁
    compute b n = T.map (sufficient b (stable-three n)) three-class

    two-tests : T.∥ StableStem ∥₁ ≃ (Binary × Nonzero)
    two-tests = propBiimpl→Equiv T.squash₁ (isProp× (isPropBound 16 _) (isProp¬ _))
      (λ r → let b , t , _ = fst abstract-iff r in b , boundary t)
      (λ { (b , n) → compute b n })

    via-power : EightTest → PowerIdentity → T.∥ StableStem ∥₁
    via-power u p = T.map (from-eight u (power-boundary p)) three-class

    generator : EightTest → PowerIdentity → OddTests K σ → AtOne K σ
    generator u p = marked-from-eight u (power-boundary p)
