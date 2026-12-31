{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenFive where

-- The length-five graph rules out five-torsion in the entire
-- nineteenth diagonal on odd spheres, starting at S³.

open import Cubical.Foundations.Prelude

private module FourthImage where
  -- The two relevant sphere groups for M(14,5) have stems eleven
  -- and twelve. Their orders are both prime to five.

  import Cubical.HITs.PropositionalTruncation as T

  private module Suspended where
    -- Filter the suspended 22-skeleton by the last two Moore pairs.
    -- In degree 26 the last pair has exponent dividing 11², and
    -- the preceding pair has exponent dividing four.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.HITs.Susp using (Susp^'; Susp∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
    open import StemSeven.NineRunExcision using (up; c-up; cf-up)
    open import RelativeMultiple using (Divisible; Killed)
    open import MooreSuspendedComparison using (raise; shift)
    import TenIncidence as Ten
    import ElevenIncidence as Eleven
    import ElevenCircleLayer
    open import ThreeByThree using (send)
    import FourteenMooreExponent as Exp
    import SuspendedPairDivision as Layer
    import EnhancedDegrees
    import DivisibleComparison
    import FourteenThirdCircle as Circle
    import MooreCyclic
    import MooreIncidence
    import NineIncidence as Nine

    module M = MooreCyclic.Model 12 5 using (Y)

    S : Type₀ → Pointed₀
    S A = Susp∙ (Susp^' 4 A)

    private
      module Below (s : Nine.Model) where
        module J = Circle.On s using (module A₅; module A₉; module B₅; module Five)
        open J.Five using (X; U; f; comparison; small; conn)
        V = S (typ X)
        W = S (typ U)

        abstract
          divide : (n : ℕ) → isConnected 5 (typ M.Y) → isContr (π' (4 + n) M.Y) → isContr (π' (5 + n) M.Y) →
            Divisible 5 (π'Gr (4 + n) W)
          divide n c l h x = T.rec T.squash₁ (λ { (q , a) →
            DivisibleComparison.From.target n 5 {A = M.Y} {X = V} {B = W}
              c (isConnectedSubtr 4 5 (c-up 5 4 J.A₅.next))
              (isConnectedSubtr 3 6 (c-up 5 4 J.A₉.next))
              q a (up 5 f , refl) (isConnectedFunSubtr 4 5 _ (cf-up 5 4 f conn))
              (raise 5 5 (pt X) f comparison) l h x })
            (shift 5 7 4 5 (pt X) (J.B₅.retain 5 small))

    module Tenth (s : Ten.Model) where
      open Ten.Model s
      open Nine.Model previous using (a₁₈)
      module A = Below previous using (module J; divide)
      module L = Layer.At 14 3 5 A.J.A₉.next a₁₈ a₁₉ using (B; Y; divide; g)
      module V = MooreIncidence.Pair 22 (up 4 L.g) using (module First)

      abstract
        upper : Killed 2 (π'Gr 24 L.Y)
        upper x = T.rec (ST.squash₂ _ _) (λ { (p , t) →
          V.First.first (22 , refl) (22 , refl) 9
            (EnhancedDegrees.suspend-degree 5 18 10 (L.g , p) t) (EnhancedDegrees.first 21) x }) pointed

        divide : isConnected 5 (typ M.Y) → isContr (π' 24 M.Y) → isContr (π' 25 M.Y) →
          Divisible 5 (π'Gr 24 L.B)
        divide c l h = L.divide 2 3 1 refl upper (A.divide 20 c l h)

    module On (s : Eleven.Model) where
      open Eleven.Model s
      open Ten.Model previous using (a₁₉; a₂₀)
      module J = ElevenCircleLayer.At s
      module A = Below J.t using (module J; divide)
      module TenPair = Layer.At 15 2 5 A.J.A₉.next J.a₁₈ a₁₉ using (Y; divide; g)
      module ElevenPair = Layer.At 15 4 5 J.A₁₀.next a₂₀ a₂₁ using (Y; divide; g)

      private
        module V = Exp.At 23 22 (up 4 TenPair.g) (21 , refl) using (b; bound)
        module W = Exp.At 23 24 (up 4 ElevenPair.g) (25 , refl) using (module DegreeMap; bound)

        abstract
          ten : Killed 4 (π'Gr 25 TenPair.Y)
          ten = V.bound 2 2 (λ x → send {n = 2} V.b x (EnhancedDegrees.second 20 x))
            (λ x _ → EnhancedDegrees.first 21 x)

          eleven : Killed 121 (π'Gr 25 ElevenPair.Y)
          eleven x = T.rec (ST.squash₂ _ _) (λ { (p , t) →
            let module U = W.DegreeMap (24 , refl) (25 , refl) 11
                  (EnhancedDegrees.suspend-degree 5 20 11 (ElevenPair.g , p) t)
            in W.bound 11 11 U.low U.high x }) pointed

      abstract
        divide : isConnected 5 (typ M.Y) → isContr (π' 25 M.Y) → isContr (π' 26 M.Y) →
          Divisible 5 (π'Gr 25 (S (Eleven.On.X s)))
        divide c l h = ElevenPair.divide 121 1 24 refl eleven
          (TenPair.divide 4 4 3 refl ten (A.divide 21 c l h))

  open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
  open import Cubical.Homotopy.Group.Base using (π')
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ChosenCharts using (module All)
  open import RimProjection using (complete)
  open import ElevenIncidence using (Model; stages; module On)
  import FifthMooreGaps as M
  import TwelfthStable
  import MooreGap
  import FourthCircleEvaluation
  import TenIncidence as Ten

  open FourthCircleEvaluation.At 18 5

  private
    module A = MooreGap.At 12 5 23 (1 , refl) (0 , refl) (1 , refl) (0 , refl) using (gap)
    module U = All complete using (eleven)

    abstract
      gap : isContr (π' 26 M.Five.Y)
      gap = A.gap 504 1 (inverse 5 504 4 403 refl) (inverse 1 5 1 4 refl)
        (Chart.period 503 _ (U.eleven 1)) (λ _ → isContr→isProp (TwelfthStable.stable 0) _ _)

    module At (s : Model) where
      module J = On s
      module R = Through J.read (isConnectedFunSubtr 22 1 J.read J.connected) using (divide)

      abstract
        divide : (x : fst G) → D.Has (fst E x)
        divide = R.divide (Suspended.On.divide s M.connected M.twenty-five gap)

  module Eighteen where
    module T₀ = FourthCircleEvaluation.At 17 5 using (module D; module Through; E; G)

    abstract
      divide : (x : fst T₀.G) → T₀.D.Has (fst T₀.E x)
      divide x = T.rec T.squash₁ (λ s → T₀.Through.divide (Ten.On.read s) (Ten.On.connected s)
        (Suspended.Tenth.divide s M.connected M.twenty-four M.twenty-five) x) Ten.stages

  abstract
    divide : (x : fst G) → D.Has (fst E x)
    divide x = T.rec T.squash₁ (λ s → At.divide s x) stages

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import FiveDoubleCore using (gap; module U)
open import LengthFiveClear using (Period)
open import MultipleLift using (Divides)
open import FiveResidual using (F)
open import OddSphereFiniteness using (module Odd)
open import EtaSquareGroup using (five-three)
import FiveDoubleUpper
import FiveHopfCone as Cone
import FiveConeGaps as More
import FiveUpperResidual as Row
import DoubleImageDivision
import FiniteCancellation
import OddWordRange as W
import SeventeenThirdBound
import SixteenThirdFive
import SeventeenOddPrimes
import PrimaryVanishing
import UnstableInduction as Groups

private
  u = inverse 5 2 3 1 refl
  v = inverse 5 3 2 1 refl
  period : Period
  period = Chart.period 23 _ (third-stem 0)
  module A = FiveDoubleUpper.From SixteenThirdFive.free SeventeenOddPrimes.Five.five
    (gap 19 Cone.last) (gap 20 More.twenty-five) (gap 21 More.twenty-six)
    (Row.exists period Cone.all Cone.all-next More.clear More.clear₂)
  module R = Stem 19 using (G; stabilize)
  module H = Groups.At 3 using (G)

module Eighteen where
  abstract
    boundary : Divisible 5 (π'Gr 19 F)
    boundary = A.boundary

    previous : Divides 5 (U.At.E 19)
    previous = A.test

    divide : Divisible 5 (π'Gr 22 (S₊∙ 5))
    divide = DoubleImageDivision.At.test (S₊∙ 3) 18 5 (π'-comm 23 {A = S₊∙ 7})
      (W.At.E² 17 2 5 tt) (W.At.divides 17 2 5 tt (W.three u v))
      SeventeenThirdBound.five boundary FourthImage.Eighteen.divide

    five : Free 5 (π'Gr 22 (S₊∙ 5))
    five = FiniteCancellation.At.cancel (H.G 18) 5 (Odd.generated 1 17) divide

  module B = A.Next SeventeenThirdBound.five divide

  abstract
    source : Divisible 5 (π'Gr 20 (S₊∙ 3))
    source = B.source

    three : Free 5 (π'Gr 20 (S₊∙ 3))
    three = FiniteCancellation.At.cancel (Groups.At.G 1 18) 5 (Odd.generated 0 17) source

abstract
  boundary : Divisible 5 (π'Gr 20 F)
  boundary = Eighteen.B.divide

  previous : Divides 5 (U.At.E 20)
  previous = Eighteen.B.division

  divide : Divisible 5 (π'Gr 23 (S₊∙ 5))
  divide = DoubleImageDivision.At.test (S₊∙ 3) 19 5 (π'-comm 24 {A = S₊∙ 7})
    (W.At.E² 18 2 5 tt) (W.At.divides 18 2 5 tt (W.three u v))
    Eighteen.three boundary FourthImage.divide

  five : Free 5 (π'Gr 23 (S₊∙ 5))
  five = FiniteCancellation.At.cancel (H.G 19) 5 (Odd.generated 1 18) divide

private
  module Last = Eighteen.B.Further Eighteen.three divide (gap 22 More.twenty-seven)
    (Row.extended period (Chart.period 1 _ five-three)
      Cone.all Cone.all-next More.clear More.clear₂ More.clear₃)

abstract
  next-boundary : Divisible 5 (π'Gr 21 F)
  next-boundary = Last.further

  lifts : Divides 5 (U.At.E 21)
  lifts = Last.divisions

  source : Divisible 5 (π'Gr 21 (S₊∙ 3))
  source = Last.above

  three : Free 5 (π'Gr 21 (S₊∙ 3))
  three = FiniteCancellation.At.cancel (Groups.At.G 1 19) 5 (Odd.generated 0 18) source

  seven : Free 5 (π'Gr 25 (S₊∙ 7))
  seven = W.At.above 18 2 5 tt (W.three u v) five

  nine : Free 5 (π'Gr 27 (S₊∙ 9))
  nine = W.At.above 18 4 5 tt (W.two u v) seven

  eleven : Free 5 (π'Gr 29 (S₊∙ 11))
  eleven = W.At.above 18 6 5 tt (W.two u v) nine

  thirteen : Free 5 (π'Gr 31 (S₊∙ 13))
  thirteen = W.At.above 18 8 5 tt (W.one u) eleven

  fifteen : Free 5 (π'Gr 33 (S₊∙ 15))
  fifteen = W.At.above 18 10 5 tt (W.one u) thirteen

  seventeen : Free 5 (π'Gr 35 (S₊∙ 17))
  seventeen = W.At.above 18 12 5 tt (W.one u) fifteen

  nineteen : Free 5 (π'Gr 37 (S₊∙ 19))
  nineteen = W.At.above 18 14 5 tt (W.one u) seventeen

  twenty-one : Free 5 (R.G 0)
  twenty-one = W.At.above 18 16 5 tt (W.one u) nineteen

  stable : (k : ℕ) → Free 5 (R.G k)
  stable k = PrimaryVanishing.At.via 5 (R.stabilize k) twenty-one
