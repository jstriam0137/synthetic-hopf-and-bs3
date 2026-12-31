{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyFive where

-- No five-torsion in the twentieth stable stem. The degree-22
-- boundary from the preceding stem and the sixth suspension image
-- suffice for S⁵. Odd James comparisons then take over.

open import Cubical.Foundations.Prelude

private module TwentySixthImage where
  -- The sixth suspension of π₂₃(S³) is divisible by five. The
  -- incidence-five Moore space is now M(16,5), with the adjacent
  -- stems eleven, twelve and thirteen all prime to five.

  open import Cubical.Foundations.Pointed
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST

  private module CircleImageSixth where
    -- Two more suspensions of the fourth-circle factorization put the
    -- incidence-five Moore space into the excision range at π₂₉.

    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Connected using (isConnectedFun)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
    open import SuspensionComposition using (iterate; module Along)
    open import RelativeMultiple using (Divisible)
    open import StemSeven.MooreJamesCell using (R)
    import ScalarDivision
    import SuspendedClasses as S
    import FourthCircleEvaluation
    import SuspendedPairDivision

    module At (n p : ℕ) where
      module A = FourthCircleEvaluation.At n p
      G = A.G
      E = iterate (3 + n) 2 6
      H = π'Gr (9 + n) (S₊∙ 9)
      module D = ScalarDivision.At H (π'-comm (8 + n) {A = S₊∙ 9}) p using (Has; along)

      module Through {X : Type₀} (i : X → R) (c : isConnectedFun (4 + n) i) where
        module V = A.Through.V i c using (f; factors; send)
        private
          f = π'∘∙Hom (9 + n) (S.up∙ 2 V.f)
          h = iterate (7 + n) 6 2
          abstract
            image : Divisible p (π'Gr (9 + n) (S.S 2 (SuspendedPairDivision.S X))) →
              (x : fst (π'Gr (7 + n) (SuspendedPairDivision.S X))) → D.Has (fst h (fst V.send x))
            image d = ST.elim (λ _ → isProp→isSet T.squash₁) λ u →
              subst D.Has (sym (Along.computes (7 + n) 6 2 (V.f ∘∙ u) ∙ S.compose-class 2 V.f u))
                (D.along f d ST.∣ S.up∙ 2 u ∣₂)

        abstract
          divide : Divisible p (π'Gr (9 + n) (S.S 2 (SuspendedPairDivision.S X))) →
            (x : fst G) → D.Has (fst E x)
          divide d x = T.rec T.squash₁
            (λ { (v , t) → subst D.Has (cong (fst h) t) (image d v) }) (V.factors x)

  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
  open import StemSeven.NineRunExcision using (up; c-up; cf-up)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StableStems.Third using (third-stem)
  open import RelativeMultiple using (Divisible; Killed)
  open import MooreSuspendedComparison using (raise; shift)
  open import ChosenCharts using (module All)
  open import RimProjection using (complete)
  open import ThreeByThree using (send)

  open CircleImageSixth.At 19 5 using (G; E; module D; module Through)
  import TenIncidence as Ten
  import ElevenIncidence as Eleven
  import ElevenCircleLayer
  import FourteenMooreExponent as Exp
  import SuspendedPairDivision as Layer
  import EnhancedDegrees
  import DivisibleComparison
  import FourteenThirdCircle as Circle
  import MooreCyclic
  import MooreGap
  import TwelfthStable
  import ThirteenComplete

  private
    module M = MooreCyclic.Model 14 5 using (Y; g)
    module Low = MooreGap.At 14 5 25 (3 , refl) (2 , refl) (3 , refl) (2 , refl) using (gap)
    module High = MooreGap.At 14 5 26 (2 , refl) (1 , refl) (2 , refl) (1 , refl) using (gap)
    open Layer.Shift 2 using (S; module At)

    abstract
      connected : isConnected 5 (typ M.Y)
      connected = isConnectedSubtr 5 12 (isConnectedCofib 15 {f = fst M.g}
        (isConnectedFunCancel' (fst M.g) (λ _ → tt) 16
          (isConnected→isConnectedFun 17 (sphereConnected 16))
          (isConnected→isConnectedFun 16 (isConnectedSubtr 16 1 (sphereConnected 16)))))

      below : isContr (π' 28 M.Y)
      below = Low.gap 504 1 (inverse 5 504 4 403 refl) (inverse 1 5 1 4 refl)
        (Chart.period 503 _ (All.eleven complete 3))
        (λ _ → isContr→isProp (TwelfthStable.stable 2) _ _)

      here : isContr (π' 29 M.Y)
      here = High.gap 1 3 (inverse 5 1 1 0 refl) (inverse 3 5 2 3 refl)
        (λ _ → isContr→isProp (TwelfthStable.stable 2) _ _)
        (Chart.period 2 _ (ThirteenComplete.stable 1))

    module On (s : Eleven.Model) where
      open Eleven.Model s
      open Ten.Model previous using (a₁₉; a₂₀)
      module J = ElevenCircleLayer.At s using (module A₁₀; a₁₈; t)
      module A = Circle.On J.t
      module TenPair = At 14 3 5 A.A₉.next J.a₁₈ a₁₉ using (Y; divide; g)
      module ElevenPair = At 14 5 5 J.A₁₀.next a₂₀ a₂₁ using (Y; divide; g)
      module V = Exp.At 26 24 (up 6 TenPair.g) (22 , refl) using (b; bound)
      module W = Exp.At 26 26 (up 6 ElevenPair.g) (26 , refl) using (module DegreeMap; bound)
      open A.Five using (X; U; f; comparison; small; conn)
      module R = Through (Eleven.On.read s) (Eleven.On.connected s) using (divide)

      abstract
        initial : Divisible 5 (π'Gr 28 (S (typ U)))
        initial x = T.rec T.squash₁ (λ { (q , a) →
          DivisibleComparison.From.target 24 5 {A = M.Y} {X = S (typ X)} {B = S (typ U)}
            connected (isConnectedSubtr 4 7 (c-up 7 4 A.A₅.next))
            (isConnectedSubtr 3 8 (c-up 7 4 A.A₉.next))
            q a (up 7 f , refl) (isConnectedFunSubtr 4 7 _ (cf-up 7 4 f conn))
            (raise 7 5 (pt X) f comparison) below here x })
          (shift 7 7 4 5 (pt X) (A.B₅.retain 5 small))

        ten : Killed 48 (π'Gr 28 TenPair.Y)
        ten = V.bound 24 2 (λ x → send {n = 24} V.b x (Chart.period 23 _ (third-stem 21) x))
          (λ x _ → EnhancedDegrees.second 22 x)

        eleven : Killed 121 (π'Gr 28 ElevenPair.Y)
        eleven x = T.rec (ST.squash₂ _ _) (λ { (p , t) →
          let module L = W.DegreeMap (25 , refl) (26 , refl) 11
                (EnhancedDegrees.suspend-degree 7 20 11 (ElevenPair.g , p) t)
          in W.bound 11 11 L.low L.high x }) pointed

        test : (x : fst G) → D.Has (fst E x)
        test = R.divide (ElevenPair.divide 121 1 24 refl eleven
          (TenPair.divide 48 2 19 refl ten initial))

  abstract
    divide : (x : fst G) → D.Has (fst E x)
    divide x = T.rec T.squash₁ (λ s → On.test s x) Eleven.stages

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import StableStems.Range using (module Stem)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import MultipleLift using (module By; Divides)
open import OddSphereFiniteness using (module Odd)
import DoubleImageDivision
import FiniteCancellation
import OddWordRange as W
import PrimaryVanishing
import UnstableInduction as Groups
import NineteenFive as Lower

private
  u = inverse 5 2 3 1 refl
  v = inverse 5 3 2 1 refl
  module A = W.At 19 2 5 tt
  module B = W.At 19 4 5 tt using (E²; divides)
  module R = Stem 20 using (G; stabilize; step)
  fourth = compGroupHom A.E² B.E²

  abstract
    comparison : Divides 5 fourth
    comparison = By.compose 5 A.E² B.E² (A.divides (W.three u v)) (B.divides (W.two u v))

abstract
  divide : Divisible 5 (π'Gr 24 (S₊∙ 5))
  divide = DoubleImageDivision.At.test (S₊∙ 3) 20 5 (π'-comm 27 {A = S₊∙ 9})
    fourth comparison Lower.three Lower.next-boundary TwentySixthImage.divide

  five : Free 5 (π'Gr 24 (S₊∙ 5))
  five = FiniteCancellation.At.cancel (Groups.At.G 3 20) 5 (Odd.generated 1 19) divide

  seven : Free 5 (π'Gr 26 (S₊∙ 7))
  seven = W.At.above 19 2 5 tt (W.three u v) five

  nine : Free 5 (π'Gr 28 (S₊∙ 9))
  nine = W.At.above 19 4 5 tt (W.two u v) seven

  eleven : Free 5 (π'Gr 30 (S₊∙ 11))
  eleven = W.At.above 19 6 5 tt (W.two u v) nine

  thirteen : Free 5 (π'Gr 32 (S₊∙ 13))
  thirteen = W.At.above 19 8 5 tt (W.one u) eleven

  fifteen : Free 5 (π'Gr 34 (S₊∙ 15))
  fifteen = W.At.above 19 10 5 tt (W.one u) thirteen

  seventeen : Free 5 (π'Gr 36 (S₊∙ 17))
  seventeen = W.At.above 19 12 5 tt (W.one u) fifteen

  nineteen : Free 5 (π'Gr 38 (S₊∙ 19))
  nineteen = W.At.above 19 14 5 tt (W.one u) seventeen

  twenty-one : Free 5 (π'Gr 40 (S₊∙ 21))
  twenty-one = W.At.above 19 16 5 tt (W.one u) nineteen

  twenty-three : Free 5 (π'Gr 42 (S₊∙ 23))
  twenty-three = W.At.above 19 18 5 tt (W.one u) twenty-one

  base : Free 5 (R.G 0)
  base = PrimaryVanishing.At.via 5 (invGroupEquiv (R.step 0)) twenty-three

  stable : (k : ℕ) → Free 5 (R.G k)
  stable k = PrimaryVanishing.At.via 5 (R.stabilize k) base
