{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyThird where

-- The James invariant embeds π₂₃S³ in π₂₃S⁵. Its image is a Klein
-- four-group, calculated by the two preceding ordered binary charts.
-- The Hopf fibrations also give π₂₃S² and π₂₄S⁴.

open import Cubical.Foundations.Prelude

private module TwentyThirdPower where
  -- All classes on the third sphere in the twentieth stem have
  -- 2-power order. No choice of a Sylow subgroup is required.

  import Cubical.HITs.PropositionalTruncation as T
  open import PrimaryVanishing using (Free)
  open import ThreeByThree using (Period)

  private module BinarySupport where
    -- A bounded abelian group with no odd-prime torsion is 2-primary.
    open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _^_)
    open import Cubical.Data.Nat.Order using (¬-<-zero; pred-≤-pred)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import StemSeven.TorsionTransfer using (Comm)
    open import PrimeUnits using (Prime)
    open import BoundedSuspension using (Bounded)
    import PrimeSupport

    module At {G : Group₀} (c : Comm G) (bounded : Bounded G)
        (odd : (i : ℕ) → Prime (3 + i) → Free (3 + i) G) where
      private
        module A = PrimeSupport.At {G} c 2 using (module For; Clear; free)
        cases : (x : fst G) (p : ℕ) → Prime p → (p ≡ 2) ⊎ A.Clear p x
        cases x zero a = Empty.rec (¬-<-zero (fst a))
        cases x 1 a = Empty.rec (¬-<-zero (pred-≤-pred (fst a)))
        cases x 2 a = inl refl
        cases x (suc (suc (suc i))) a = inr (A.free (3 + i) (odd i a) x)

      abstract
        binary : (x : fst G) → T.∥ Σ[ r ∈ ℕ ] Period (2 ^ r) G x ∥₁
        binary x = T.rec T.squash₁ (λ { (n , h) → A.For.primary x (cases x) n (h x) }) bounded

  open import Cubical.Data.Nat using (ℕ; _+_; _^_)
  import Cubical.Data.Sum as Sum
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import FirstPrimeCharts using (Prime)
  open import OddSphereFiniteness using (module Odd)
  open import TwentyPrimeRange using (module Only; module High; module Gap)
  import TwentyLowTernary
  import TwentyThirdFive
  import TwentySeven

  G = π'Gr 22 (S₊∙ 3)

  private
    module A = Only G TwentyThirdFive.three TwentySeven.three (Gap.odd-sphere 0)
      (λ i h → High.odd i h 0)

    abstract
      odd : (i : ℕ) → Prime (3 + i) → Free (3 + i) G
      odd i p = Sum.rec (λ e → subst (λ q → Free q G) (sym e) TwentyLowTernary.three)
        (λ h → h) (A.outside i p)

    module B = BinarySupport.At {G} (π'-comm 21 {A = S₊∙ 3}) (Odd.bounded 0 19) odd using (binary)

  abstract
    binary : (x : fst G) → T.∥ Σ[ r ∈ ℕ ] Period (2 ^ r) G x ∥₁
    binary = B.binary

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)

private module TwentyThirdShort where
  -- The short binary axis of π₂₂S³ can be chosen in the kernel of η₃E.
  -- Compose a Moore half of η₃ with the suspension of the second old axis.

  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import ThreeByThree using (Period)
  open import SuspendedEtaChain using (η₃; four-three-square)
  open import ReflectingJamesReadout using (james; comparison)
  open import SeventeenJamesKernel using (basis)
  open import SplitKernel using (e₁; e₂)
  open import MooreHalfComparison using (module A)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import MooreHalfComposition using (module Along)
  open import MooreHalfNullity using (module AtDegree; module Extend)
  open import ThirdFirstSuspensions using (post; six)
  open import NineteenThirdChart using (Chart; Short; source)
  open import NineteenThirdIntegral using (module Binary)
  open import NineteenThirdLow using (module Selected)
  open import SeventeenLowMarked using (third)
  import MooreJamesThird as Moore
  open ST using (∣_∣₂)

  private
    module X = GroupStr (snd A.G)
    E₂ = suspMapπ'Hom {A = S₊∙ 2} 18
    E₃ = suspMapπ'Hom {A = S₊∙ 3} 18
    module First = Along james 3 19 using (product)
    module D = AtDegree james 19 using (HalfNull)
    module V (s : Short) = Binary.With s (Selected.select e₁)
    abstract
      first : (w : π' 19 (S₊∙ 3)) →
        fst E₂ (ST.map (HopfMap ∘∙_) w) ≡ First.product ∣ η₃ ∣₂ (fst E₃ w)
      first = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
        (suspend-composite-at 2 18 HopfMap g)

      two-eta : Period 2 A.G ∣ η₃ ∣₂
      two-eta = cong (∣ η₃ ∣₂ X.·_) (X.·IdR ∣ η₃ ∣₂) ∙ four-three-square ∣ η₃ ∣₂

      short : T.∥ D.HalfNull (fst source e₂) ∥₁
      short = T.map (λ z → subst D.HalfNull (sym (third ∙ first (fst basis e₂)))
        (Extend.extend james 3 19 ∣ η₃ ∣₂ (z , six (fst z)) (fst E₃ (fst basis e₂))))
        (T.rec T.squash₁ (λ p → Moore.On.Degree.exists james p 3 ∣ η₃ ∣₂ two-eta) comparison)

  abstract
    axis : T.∥ Σ[ b ∈ Chart ] isInKer (post 21) (fst (fst (fst b) (fone , fzero))) ∥₁
    axis = T.map (λ { (s , t) → V.chart s , cong (fst (post 21)) (V.first s) ∙ t }) short

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; secEq)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import ChosenCharts using (_⊕_)
open import SplitKernel using (Klein)
open import BinaryFlagChart using (Four)
open import ThreeByThree using (send; Period)
open import UnstableClient using (quaternionic)
open import ThirteenLow using (module Hopf)
open import OddSphereFiniteness using (module Odd)
open import SeventeenLowMarked using (twenty-three)
open import SeventeenSeven using (twenty-four-seven)
open import EighteenFourthLine using (three-keys)
open import EighteenLowerBounds using (five)
open import NineteenThirdTransition using (p; z; result)
open import ThirdBoundaryCriterion using (G)
open import ThirdPlaneJames using (module Plane; module Twice)
import PlaneExchange
import EighteenBinaryMarked as Earlier
import EighteenThirdInput as Input
import EighteenFourthKernel
import EighteenThirdIntegral
import EighteenFiveSixMarked
import NineteenRhoLift
import NineteenThirdNonzero
import NineteenThirdIntegral
import NineteenFifthBinary as Fifth
import NineteenFifthHeight
import NineteenSixChart as Six
import ThirdEtaAction as Eta

H = Plane.Entry.H
E₂ = suspMapπ'Hom {A = S₊∙ 2} 21

private
  module Calculation = Plane.From (Twice.period 21) (Twice.period 22) (Eta.At.two 21)
    TwentyThirdShort.axis Fifth.long (fst Fifth.Axis.order)
    (λ t → snd Fifth.Axis.order (send {n = 4} Six.E² Fifth.long t))
    NineteenThirdIntegral.Binary.reduced (NineteenFifthHeight.Given.reduced Fifth.upper)
    (Odd.bounded 0 18) (Odd.bounded 1 18) TwentyThirdPower.binary
    EighteenThirdIntegral.exponent EighteenFiveSixMarked.Both.five

  e₁₆ : Fin 16 ≃ fst Plane.U.group
  e₁₆ = compEquiv three-keys (fst Earlier.third)

  e₃₂ : Fin 32 ≃ fst Plane.V.group
  e₃₂ = compEquiv (invEquiv (factorEquiv {8} {4}))
    (compEquiv (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2}))) (fst Earlier.fifth))

  cases = snd (snd (result (EighteenFourthKernel.three five 2)))
  live = NineteenThirdNonzero.live NineteenRhoLift.exists cases
  w = fst p PlaneExchange.b
  involution : Period 2 Plane.Entry.A w
  involution = Eta.At.two 19 (fst (Input.At.lower twenty-three) PlaneExchange.b)

open Calculation public using (inject; exponent; vanishing)

abstract
  suspension : (x : fst (π'Gr 21 (S₊∙ 2))) → isInKer E₂ x
  suspension x = cong (fst E₂) (sym (secEq e x)) ∙ vanishing (invEq e x)
    where
    e : fst (π'Gr 21 (S₊∙ 3)) ≃ fst (π'Gr 21 (S₊∙ 2))
    e = fst (Hopf.chart 19)

  twenty-three-three : GroupEquiv Klein G
  twenty-three-three = Calculation.chart e₁₆ e₃₂ z live w involution refl cases

twenty-three-two : GroupEquiv Klein (π'Gr 22 (S₊∙ 2))
twenty-three-two = compGroupEquiv twenty-three-three (Hopf.chart 20)

twenty-four-four : GroupEquiv (Four ⊕ Klein) (π'Gr 23 (S₊∙ 4))
twenty-four-four = compGroupEquiv (GroupEquivDirProd twenty-four-seven twenty-three-three)
  (quaternionic 22)
