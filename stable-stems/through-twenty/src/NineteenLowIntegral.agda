{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenLowIntegral where

-- The order-eight axis on S⁵ is normalized by ξ. The short axis is fixed by its suspension
-- 8W₆σ². On S¹⁰ the second ternary generator is W₁₀β₁₉.

open import Cubical.Foundations.Prelude

private module TenthTernary where
  -- The two order-three axes in π₂₉(S¹⁰) are suspension of the
  -- marked ninth-sphere class and W₁₀β₁(19). Suspension kills
  -- the latter and carries the former to the stable line.

  private module TernaryCyclicFactor where
    -- Normalize the order-three summand of C₆ by residue four.
    -- This convention agrees with the marked β₁ in the tenth stem.

    open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Fin.Base using (fone)
    open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ChosenCharts using (C)
    open import MultipleLift using (module By)
    open import PrimaryHeight using (cancel)
    open import PrimeTransfer using (Reduced; module Along)
    import CyclicSubgroupChart

    private
      module A = CyclicSubgroupChart.At {C 6} +ₘ-comm 1 1 5 refl idGroupEquiv
      f = Torsion.scale (C 3) +ₘ-comm 2
      i : GroupHom A.B.group (C 6)
      i = fst , makeIsGroupHom λ _ _ → refl

      abstract
        twice : (x : fst (C 3)) → fst f (fst f x) ≡ x
        twice x = snd (inverse 3 2 2 1 refl) (C 3) x (Chart.period 2 _ idGroupEquiv x)

        small : Reduced 3 (C 6)
        small x e = cancel {C 6} 3 2 (inverse 3 2 2 1 refl) _ e
          (sym (multiply (C 6) x 2 3) ∙ Chart.period 5 _ idGroupEquiv x)

      flip : GroupEquiv (C 3) (C 3)
      flip = isoToEquiv (iso (fst f) (fst f) twice twice) , snd f
      to = compGroupEquiv flip A.chart

      abstract
        four : fst (fst (fst to) fone) ≡ (4 , tt)
        four = homPresℤ· (compGroupHom (GroupEquiv→GroupHom A.chart) i) fone (pos 2)
          ∙ cong (pos 2 ℤ[ C 6 ]·_) A.marked

    module At {G : Group₀} (c : Comm G) (e : GroupEquiv (C 6) G) where
      module Primary = Torsion G c 3
      private module T = Along 3 +ₘ-comm c (GroupEquiv→GroupHom e) (By.equivalence 3 e) small
      open T public using (reduce) renaming (target to reduced)

      chart : GroupEquiv (C 3) Primary.group
      chart = compGroupEquiv to T.equivalence

      marked : fst (fst (fst chart) fone) ≡ fst (fst e) (4 , tt)
      marked = cong (fst (fst e)) four

  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
  open import ChosenCharts using (C; _⊕_)
  open import NineteenTenTransfer using (E; P; Y; split)
  import TenthComplete as Ten
  import TenthWhiteheadReduction as Next
  import NineteenNinthTernary as Earlier

  import PrimePairTransfer
  import NineKernel

  G = Y
  comm = π'-comm 27 {A = S₊∙ 10}
  private
    b = π'-comm 27 {A = S₊∙ 19}
    module Axis = TernaryCyclicFactor.At b (Ten.stable 7)
    module Pair = PrimePairTransfer.At 3 Earlier.comm b comm E P split Earlier.reduced Axis.reduced
    module Marked = Pair.Marked Earlier.chart Axis.chart

  open Pair public using (reduced; reduce) renaming (module Z to Primary)
  open Marked public using (chart)

  suspended = fst E Earlier.generator
  whitehead = fst P (Ten.Stable.beta 7)

  abstract
    first : fst (fst (fst chart) (fone , fzero)) ≡ suspended
    first = Marked.first fone ∙ cong (fst E) Earlier.marked

    second : fst (fst (fst chart) (fzero , fone)) ≡ whitehead
    second = Marked.second fone ∙ cong (fst P) (Axis.marked ∙ Ten.Stable.residue-four 7)

    killed : isInKer Next.E whitehead
    killed = NineKernel.James.Degree.killed 8 27 (Ten.Stable.beta 7)

  twenty-nine-ten : GroupEquiv (C 3 ⊕ C 3) Primary.group
  twenty-nine-ten = chart

private module LowFactors where
  -- The two odd axes are supplied uniformly by first occurrence at
  -- eleven and the marked cubic calculation. The tenth sphere has
  -- an extra cubic axis, the Whitehead class W₁₀β₁.

  private module EvenVanishing where
    -- No element of order five or seven occurs on these even spheres.
    -- Each transfer is along the actual suspension homomorphism.

    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import PrimaryVanishing using (Free)

    private module EvenRange where
      -- The extra James factor contributes no odd torsion above S¹⁰.
      -- At S¹⁰ it is the tenth stem, so the transfer there excludes 3.
      open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
      open import Cubical.Homotopy.Group.Base using (π'-comm)
      open import Cubical.Algebra.Group.Base using (Group₀)
      open import MultipleLift using (Divides)
      open import StemSeven.TorsionTransfer using (Inverse; compose)
      open import StemSeven.Cyclic120 using (module Chart)
      open import PeriodCharts using (along; both; period)
      open import PowerTorsion using (power-inverse)
      open import PrimaryHeight using (cancel)
      open import StableSecond using (second-stem)
      open import StableStems.Vanishing using (fourth-stem)
      open import MarkedSixth using (sixth-stem)
      open import EighthClassification using (eighth-stem)
      open import ChosenCharts using (C)
      open import FourteenSelected using (twenty-five-eleven)
      import SixteenFromFive
      import TwelfthStable
      import TenthComplete
      import SphereLoopGenerator
      import OddJamesSuspension
      import FirstSuspension

      module At (i : ℕ) (u : Inverse (suc i) 2) where
        p = suc i
        module J (r : ℕ) = OddJamesSuspension.At r p u 18
        module Step (r : ℕ) (h : Free p (J.High r)) =
          FirstSuspension.Image p (π'-comm (2 + (r · 2 + 18)) {A = S₊∙ (3 + r · 2)})
            (π'-comm (3 + (r · 2 + 18)) {A = S₊∙ (4 + r · 2)}) (J.E r) (J.divide r h)

        abstract
          four : Free p (J.High 0)
          four x a = cancel {J.High 0} p 2 u x a (SixteenFromFive.exponent x)

          six : Free p (J.High 1)
          six x a = cancel {J.High 1} p 16 (power-inverse {p} {2} u 4) x a
            (along 16 twenty-five-eleven (both {C 16} {C 2} 16 (period 15 1) (period 1 8)) x)

          eight : Free p (J.High 2)
          eight x _ = isContr→isProp (TwelfthStable.stable 1) _ _

          ten : Inverse p 3 → Free p (J.High 3)
          ten v x a = cancel {J.High 3} p 6 (compose {p} {2} {3} u v) x a
            (Chart.period 5 _ (TenthComplete.stable 7) x)

          twelve : Free p (J.High 4)
          twelve x a = cancel {J.High 4} p 2 u x a
            (along 2 (eighth-stem 13) (both {C 2} {C 2} 2 (period 1 1) (period 1 1)) x)

          fourteen : Free p (J.High 5)
          fourteen x a = cancel {J.High 5} p 2 u x a (Chart.period 1 _ (sixth-stem 19) x)

          sixteen : Free p (J.High 6)
          sixteen x _ = isContr→isProp (fourth-stem 25) _ _

          eighteen : Free p (J.High 7)
          eighteen x a = cancel {J.High 7} p 2 u x a (Chart.period 1 _ (second-stem 31) x)

          twenty : Free p (J.High 8)
          twenty = SphereLoopGenerator.free 38 i

        module Four     = Step 0 four
        module Six      = Step 1 six
        module Eight    = Step 2 eight
        module Ten (v : Inverse p 3) = Step 3 (ten v)
        module Twelve   = Step 4 twelve
        module Fourteen = Step 5 fourteen
        module Sixteen  = Step 6 sixteen
        module Eighteen = Step 7 eighteen
        module Twenty   = Step 8 twenty

    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import StemSeven.TorsionTransfer using (inverse)
    open import NineteenOddFactors using (module Seven)
    import NineteenFive as Five
    import PrimaryVanishing
    import ThirteenLow as Low

    private
      module A = EvenRange.At 4 (inverse 5 2 3 1 refl)
      module B = EvenRange.At 6 (inverse 7 2 4 1 refl)
      module U = A.Ten (inverse 5 3 2 1 refl)
      module V = B.Ten (inverse 7 3 5 2 refl)

    module AtFive where
      abstract
        shifted : Free 5 (π'Gr 21 (S₊∙ 2))
        shifted = PrimaryVanishing.At.via 5 (Low.Hopf.chart 19) Five.three

        four : Free 5 (π'Gr 22 (S₊∙ 4))
        four = A.Four.free Five.three

        six : Free 5 (π'Gr 24 (S₊∙ 6))
        six = A.Six.free Five.five

        eight : Free 5 (π'Gr 26 (S₊∙ 8))
        eight = A.Eight.free Five.seven

        ten : Free 5 (π'Gr 28 (S₊∙ 10))
        ten = U.free Five.nine

        twelve : Free 5 (π'Gr 30 (S₊∙ 12))
        twelve = A.Twelve.free Five.eleven

        fourteen : Free 5 (π'Gr 32 (S₊∙ 14))
        fourteen = A.Fourteen.free Five.thirteen

        sixteen : Free 5 (π'Gr 34 (S₊∙ 16))
        sixteen = A.Sixteen.free Five.fifteen

        eighteen : Free 5 (π'Gr 36 (S₊∙ 18))
        eighteen = A.Eighteen.free Five.seventeen

        twenty : Free 5 (π'Gr 38 (S₊∙ 20))
        twenty = A.Twenty.free Five.nineteen

    module AtSeven where
      abstract
        shifted : Free 7 (π'Gr 21 (S₊∙ 2))
        shifted = PrimaryVanishing.At.via 7 (Low.Hopf.chart 19) Seven.three

        four : Free 7 (π'Gr 22 (S₊∙ 4))
        four = B.Four.free Seven.three

        six : Free 7 (π'Gr 24 (S₊∙ 6))
        six = B.Six.free Seven.five

        eight : Free 7 (π'Gr 26 (S₊∙ 8))
        eight = B.Eight.free Seven.seven

        ten : Free 7 (π'Gr 28 (S₊∙ 10))
        ten = V.free Seven.nine

        twelve : Free 7 (π'Gr 30 (S₊∙ 12))
        twelve = B.Twelve.free Seven.eleven

        fourteen : Free 7 (π'Gr 32 (S₊∙ 14))
        fourteen = B.Fourteen.free Seven.thirteen

        sixteen : Free 7 (π'Gr 34 (S₊∙ 16))
        sixteen = B.Sixteen.free Seven.fifteen

        eighteen : Free 7 (π'Gr 36 (S₊∙ 18))
        eighteen = B.Eighteen.free Seven.seventeen

        twenty : Free 7 (π'Gr 38 (S₊∙ 20))
        twenty = B.Twenty.free Seven.nineteen

  open import PowerTorsion using (ExponentBound; reduced-power)
  open import ChosenCharts using (C; _⊕_)
  open import OddSphereFiniteness using (module Odd)
  open import UnstableInduction using (module At)
  open import FirstPrimeCharts using (module Eleven)
  open import NineteenOddFactors using (module Seven)
  import NineteenUnstableAssembly as Sum
  import NineteenOddSupport as Support
  import NineteenFive as Five
  import NineteenSixExact
  import NineteenEightLift
  import NineteenTenLower
  import NineteenFifthTernary as T₅
  import NineteenSixthTernary as T₆
  import NineteenSeventhTernary as T₇
  import NineteenEighthTernary as T₈
  import NineteenNinthTernary as T₉

  module I₅ = Eleven.Odd 1 using (reduced; chart)
  module F₅ (period : ExponentBound 2 8 T₅.G) where
    open Sum.At.Given (At.G 3 19) 2 (Odd.bounded 1 18)
      (reduced-power 2 3 T₅.G period)
      (Support.At.outside T₅.G Five.five Seven.five
        (λ i h → Support.High.odd i h 1))
      I₅.reduced T₅.reduced I₅.chart T₅.chart public using (module With)

  module I₆ = Eleven.Even 1 using (reduced; chart)
  module F₆ (period : ExponentBound 2 32 T₆.G) where
    open Sum.At.Given (At.G 4 19) 4 NineteenSixExact.finite
      (reduced-power 2 5 T₆.G period)
      (Support.At.outside T₆.G EvenVanishing.AtFive.six EvenVanishing.AtSeven.six
        (λ i h → Support.High.EvenAt.free i h 1))
      I₆.reduced T₆.reduced I₆.chart T₆.chart public using (module With)

  module I₇ = Eleven.Odd 2 using (reduced; chart)
  module F₇ (period : ExponentBound 2 8 T₇.G) where
    open Sum.At.Given (At.G 5 19) 2 (Odd.bounded 2 18)
      (reduced-power 2 3 T₇.G period)
      (Support.At.outside T₇.G Five.seven Seven.seven
        (λ i h → Support.High.odd i h 2))
      I₇.reduced T₇.reduced I₇.chart T₇.chart public using (module With)

  module I₈ = Eleven.Even 2 using (reduced; chart)
  module F₈ (period : ExponentBound 2 8 T₈.G) where
    open Sum.At.Given (At.G 6 19) 2 NineteenEightLift.finite
      (reduced-power 2 3 T₈.G period)
      (Support.At.outside T₈.G EvenVanishing.AtFive.eight EvenVanishing.AtSeven.eight
        (λ i h → Support.High.EvenAt.free i h 2))
      I₈.reduced T₈.reduced I₈.chart T₈.chart public using (module With)

  module I₉ = Eleven.Odd 3 using (reduced; chart)
  module F₉ (period : ExponentBound 2 8 T₉.G) where
    open Sum.At.Given (At.G 7 19) 2 (Odd.bounded 3 18)
      (reduced-power 2 3 T₉.G period)
      (Support.At.outside T₉.G Five.nine Seven.nine
        (λ i h → Support.High.odd i h 3))
      I₉.reduced T₉.reduced I₉.chart T₉.chart public using (module With)

  module I₁₀ = Eleven.Even 3 using (reduced; chart)
  module F₁₀ (period : ExponentBound 2 8 TenthTernary.G) where
    open Sum.At.WithOddAxes (At.G 8 19) 2 (C 3 ⊕ C 3) NineteenTenLower.bounded
      (reduced-power 2 3 TenthTernary.G period)
      (Support.At.outside TenthTernary.G EvenVanishing.AtFive.ten EvenVanishing.AtSeven.ten
        (λ i h → Support.High.EvenAt.free i h 3))
      I₁₀.reduced TenthTernary.reduced I₁₀.chart TenthTernary.chart public using (module With)

open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import NineteenMiddleBinary using (module S₇; module S₈; module S₉; module S₁₀)
import NineteenFifthBinary as S₅
import NineteenSixthBinary as S₆

Model = (C 8 ⊕ C 2) ⊕ (C 11 ⊕ C 3)
SixModel = (C 32 ⊕ C 8) ⊕ (C 11 ⊕ C 3)
Ten = (C 8 ⊕ C 2) ⊕ (C 11 ⊕ (C 3 ⊕ C 3))

module Five = LowFactors.F₅.With S₅.period S₅.chart
module Six = LowFactors.F₆.With S₆.period S₆.chart
module Seven = LowFactors.F₇.With S₇.period S₇.chart
module Eight = LowFactors.F₈.With S₈.period S₈.chart
module Nine = LowFactors.F₉.With S₉.period S₉.chart
module Tenth = LowFactors.F₁₀.With S₁₀.period S₁₀.chart

twenty-four-five : GroupEquiv Model (π'Gr 23 (S₊∙ 5))
twenty-four-five = Five.table

twenty-five-six : GroupEquiv SixModel (π'Gr 24 (S₊∙ 6))
twenty-five-six = Six.table

twenty-six-seven : GroupEquiv Model (π'Gr 25 (S₊∙ 7))
twenty-six-seven = Seven.table

twenty-seven-eight : GroupEquiv Model (π'Gr 26 (S₊∙ 8))
twenty-seven-eight = Eight.table

twenty-eight-nine : GroupEquiv Model (π'Gr 27 (S₊∙ 9))
twenty-eight-nine = Nine.table

twenty-nine-ten : GroupEquiv Ten (π'Gr 28 (S₊∙ 10))
twenty-nine-ten = Tenth.table

abstract
  long-five : fst (fst twenty-four-five) ((fone , fzero) , fzero , fzero) ≡ S₅.long
  long-five = Five.binary (fone , fzero) ∙ S₅.first

  short-five : fst (fst twenty-four-five) ((fzero , fone) , fzero , fzero) ≡ S₅.short
  short-five = Five.binary (fzero , fone) ∙ S₅.second

  long-six : fst (fst twenty-five-six) ((fone , fzero) , fzero , fzero) ≡ S₆.long
  long-six = Six.binary (fone , fzero) ∙ S₆.first

  short-six : fst (fst twenty-five-six) ((fzero , fone) , fzero , fzero) ≡ S₆.short
  short-six = Six.binary (fzero , fone) ∙ S₆.second

  suspended : fst (fst twenty-nine-ten) ((fzero , fzero) , fzero , fone , fzero) ≡ TenthTernary.suspended
  suspended = Tenth.three (fone , fzero) ∙ TenthTernary.first

  whitehead : fst (fst twenty-nine-ten) ((fzero , fzero) , fzero , fzero , fone) ≡ TenthTernary.whitehead
  whitehead = Tenth.three (fzero , fone) ∙ TenthTernary.second
