{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeven where

-- The only seven-primary group in stem twenty is π₃₀(S¹⁰).
-- Its generator is the Whitehead square on the Bockstein-normalized
-- first seven-primary class of S¹⁹.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import PrimaryVanishing using (Free)
open import PeriodCharts using (along; both; period)
import NineteenAway

private module TwentyAway where
  -- Modulo any p coprime to 2, 3, 5 and 11, only the incidence-seven
  -- Moore pair remains in the circle filtration. Its two adjacent groups
  -- in this range vanish. Thus there is no p-torsion on S³, and successive
  -- double suspensions carry the result up to the stable stem.

  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
  open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
  open import StemSeven.TorsionTransfer using (Inverse; inverse)
  open import StableStems.Range using (module Stem)
  open import EighthClassification using (eighth-stem)
  open import ChosenCharts using (C; K; module All)
  open import RimProjection using (complete)
  open import FifthPrimaryInputs using (two)
  open import SeventhMooreGaps using (module Seven)
  open import RelativeMultiple using (Divisible)
  open import ElevenIncidence using (Model; module On; stages)
  import MooreGap
  import CircleSevenTransfer
  import ThirdSphereExponent
  import NineteenThirdAway
  import BoundedDivision
  import OddWordRange as W
  import PrimaryVanishing

  private
    module M = MooreGap.At 11 7 19 (3 , refl) (2 , refl) (3 , refl) (2 , refl) using (gap)
    module R = Stem 20 using (G; stabilize; step)
    G = π'Gr 22 (S₊∙ 3)

  abstract
    moore-gap : isContr (π' 22 Seven.Y)
    moore-gap = M.gap 2 2 (inverse 7 2 4 1 refl) (inverse 2 7 1 3 refl)
      (two (eighth-stem 3))
      (along 2 (All.nine complete 2)
        (both {C 2} {K} 2 (period 1 1) (both 2 (period 1 1) (period 1 1))))

  module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) (k : Inverse p 11) where
    private
      module Layer (s : Model) where
        module L = NineteenThirdAway.Supported p u v w k s using (Y; lift)
        abstract
          divide : Divisible p G
          divide = CircleSevenTransfer.Read.surject 17 p L.Y (On.read s) (On.connected s)
            (L.lift 17 NineteenAway.moore-gap moore-gap)

    abstract
      divide : Divisible p G
      divide x = T.rec T.squash₁ (λ s → Layer.divide s x) stages

      three : Free p G
      three x t = T.rec (S.squash₂ _ _) (λ { (d , a) → BoundedDivision.On.cancel p G divide d a x t })
        (ThirdSphereExponent.At.exponent 19)

      five : Free p (π'Gr 24 (S₊∙ 5))
      five = W.At.above 19 0 p tt (W.five u v w) three

      seven : Free p (π'Gr 26 (S₊∙ 7))
      seven = W.At.above 19 2 p tt (W.three u v) five

      nine : Free p (π'Gr 28 (S₊∙ 9))
      nine = W.At.above 19 4 p tt (W.two u v) seven

      eleven : Free p (π'Gr 30 (S₊∙ 11))
      eleven = W.At.above 19 6 p tt (W.two u v) nine

      thirteen : Free p (π'Gr 32 (S₊∙ 13))
      thirteen = W.At.above 19 8 p tt (W.one u) eleven

      fifteen : Free p (π'Gr 34 (S₊∙ 15))
      fifteen = W.At.above 19 10 p tt (W.one u) thirteen

      seventeen : Free p (π'Gr 36 (S₊∙ 17))
      seventeen = W.At.above 19 12 p tt (W.one u) fifteen

      nineteen : Free p (π'Gr 38 (S₊∙ 19))
      nineteen = W.At.above 19 14 p tt (W.one u) seventeen

      twenty-one : Free p (π'Gr 40 (S₊∙ 21))
      twenty-one = W.At.above 19 16 p tt (W.one u) nineteen

      twenty-three : Free p (π'Gr 42 (S₊∙ 23))
      twenty-three = W.At.above 19 18 p tt (W.one u) twenty-one

      base : Free p (R.G 0)
      base = PrimaryVanishing.At.via p (invGroupEquiv (R.step 0)) twenty-three

      stable : (k : ℕ) → Free p (R.G k)
      stable k = PrimaryVanishing.At.via p (R.stabilize k) base

open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import PrimaryHeight using (cancel)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (module Along)
open import ThirteenLow using (module Hopf)
open import FirstPrimeCharts using (module Seven)
import PrimaryVanishing as Gap
import OddJamesSuspension

import OddJamesWhitehead
import SeventeenUnstableOdd
import FifteenComplete
import ThirteenComplete

private
  u = inverse 7 2 4 1 refl
  v = inverse 7 3 5 2 refl
  w = inverse 7 5 3 2 refl
  k = inverse 7 11 2 3 refl
  module J (r : ℕ) = OddJamesSuspension.At r 7 u 19

open TwentyAway.At 7 u v w k public

module Ten where
  private module W = OddJamesWhitehead.At 3 7 u 19 using (attach; compare)
  G = J.Target 3
  comm = π'-comm 28 {A = S₊∙ 10}
  module Primary = Torsion G comm 7
  module Upper = Seven.Odd 8 using (at-one; chart; generator; reduced)
  private
    abstract
      square : Divides 7 W.attach
      square = By.identify 7 (J.axis 3) W.attach W.compare (J.divide-axis 3 nine)
    module Step = Along 7 (π'-comm 28 {A = S₊∙ 19}) comm W.attach square Upper.reduced

  open Step public using (reduce) renaming (target to reduced)
  chart : GroupEquiv (C 7) Primary.group
  chart = compGroupEquiv Upper.chart Step.equivalence
  generator = fst W.attach Upper.generator
  abstract
    marked : fst (fst (fst chart) fone) ≡ generator
    marked = cong (fst W.attach) Upper.at-one

private
  abstract
    high₆ : Free 7 (J.High 1)
    high₆ x t = cancel {J.High 1} 7 240 (inverse 7 240 4 137 refl) x t
      (along 240 FifteenComplete.twenty-six-eleven
        (both {C 16 ⊕ C 2} {C 3 ⊕ C 5} 240
          (both 240 (period 15 15) (period 1 120))
          (both 240 (period 2 80) (period 4 48))) x)

    high₈ : Free 7 (J.High 2)
    high₈ x t = cancel {J.High 2} 7 3 v x t (Chart.period 2 _ (ThirteenComplete.stable 0) x)

abstract
  two : Free 7 (π'Gr 21 (S₊∙ 2))
  two = Gap.At.via 7 (Hopf.chart 19) (NineteenAway.At.three 7 u v w k)

  four : Free 7 (J.Target 0)
  four = Gap.At.along 7 (J.E 0) (J.divide 0 (SeventeenUnstableOdd.seven 3)) three

  six : Free 7 (J.Target 1)
  six = Gap.At.along 7 (J.E 1) (J.divide 1 high₆) five

  eight : Free 7 (J.Target 2)
  eight = Gap.At.along 7 (J.E 2) (J.divide 2 high₈) seven

  twelve : Free 7 (J.Target 4)
  twelve = Gap.At.along 7 (J.E 4) (J.divide 4 (Seven.Below.odd 8 (1 , refl) 10)) eleven

  fourteen : Free 7 (J.Target 5)
  fourteen = Gap.At.along 7 (J.E 5) (J.divide 5 (Seven.Below.odd 6 (3 , refl) 12)) thirteen

  sixteen : Free 7 (J.Target 6)
  sixteen = Gap.At.along 7 (J.E 6) (J.divide 6 (Seven.Below.odd 4 (5 , refl) 14)) fifteen

  eighteen : Free 7 (J.Target 7)
  eighteen = Gap.At.along 7 (J.E 7) (J.divide 7 (Seven.Below.odd 2 (7 , refl) 16)) seventeen

  twenty : Free 7 (J.Target 8)
  twenty = Gap.At.along 7 (J.E 8) (J.divide 8 (Seven.Below.odd 0 (9 , refl) 18)) nineteen

thirty-ten : GroupEquiv (C 7) Ten.Primary.group
thirty-ten = Ten.chart
