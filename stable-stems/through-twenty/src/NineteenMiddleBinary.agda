{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenMiddleBinary where

-- The marked coordinates are natural for suspension from S⁷ to S¹⁰.

private module NineteenBinaryChain where
  -- A common coordinate system for the dyadic parts on S⁷ through S¹⁰.
  -- Each label is read by stabilization and has a unique dyadic lift.

  open import Cubical.Foundations.Prelude
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms
  import BinarySaturatedMap as Labels

  private module NineteenBinaryCore where
    -- The reach and kernel proofs only see the target through a
    -- two-generator chart. Propagate its labels down the three maps.
    open import Cubical.Data.Nat using (ℕ; _^_)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import ThreeByThree using (Period)
    open import FiniteKernelLift using (chart)
    open import BinaryBounds using (Upper)
    open import ChosenCharts using (C; _⊕_)
    open import BoundedSuspension using (Bounded)
    import CyclicAxes

    A₇ = π'Gr 25 (S₊∙ 7)
    A₈ = π'Gr 26 (S₊∙ 8)
    A₉ = π'Gr 27 (S₊∙ 9)
    A₁₀ = π'Gr 28 (S₊∙ 10)
    c₇ = π'-comm 24 {A = S₊∙ 7}
    c₈ = π'-comm 25 {A = S₊∙ 8}
    c₉ = π'-comm 26 {A = S₊∙ 9}
    c₁₀ = π'-comm 27 {A = S₊∙ 10}
    E₇ = suspMapπ'Hom {A = S₊∙ 7} 25
    E₈ = suspMapπ'Hom {A = S₊∙ 8} 26
    E₉ = suspMapπ'Hom {A = S₊∙ 9} 27

    Hit : {G H : Group₀} → GroupHom G H → Type₀
    Hit {H = H} f = (r : ℕ) (x : fst H) → Period (2 ^ r) H x → isInIm f x

    module Pair {H : Group₀} (f : GroupHom A₁₀ H) (e : GroupEquiv (C 8 ⊕ C 2) H)
        (period : (v : fst H) → Period 8 H v) where
      module A = CyclicAxes.With 6 0 e using (module Lifts; left; right)
      module Given (long : isInIm f A.left) (short : isInIm f A.right)
         (finite : Bounded A₁₀) (size : Upper {A₁₀} 16 c₁₀) where
        private
          abstract
            onto : isSurjective f
            onto y = T.rec2 T.squash₁ (λ { (v , t) (w , u) →
              let module L = A.Lifts f v w t u in T.∣ L.choose y , L.section y ∣₁ }) long short

        abstract
          read-ten : Labels.Reads f
          read-ten = Labels.By.Count.reads c₁₀ f 3 period 16 (chart 8 2 (fst e)) size finite onto

    module Lower {X H : Group₀} (up : GroupHom A₁₀ X) (p : GroupHom X H) (period : (v : fst H) → Period 8 H v)
        (read-ten : Labels.Reads (compGroupHom up p)) (b₉ : Bounded A₉) (m₉ : isInjective E₉) (h₉ : Hit E₉)
        (b₈ : Bounded A₈) (m₈ : Labels.Faithful E₈) (h₈ : Hit E₈)
        (b₇ : Bounded A₇) (m₇ : isInjective E₇) (h₇ : isSurjective E₇) where
      up₉ = compGroupHom E₉ up
      up₈ = compGroupHom E₈ up₉
      up₇ = compGroupHom E₇ up₈
      f = compGroupHom up p
      g = compGroupHom up₉ p
      h = compGroupHom up₈ p
      abstract
        read-nine : Labels.Reads g
        read-nine = Labels.By.With.Along.reads c₁₀ f 3 period read-ten c₉ E₉ b₉ (λ _ x _ → m₉ x) h₉

        read-eight : Labels.Reads h
        read-eight = Labels.By.With.Along.reads c₉ g 3 period read-nine c₈ E₈ b₈ m₈ h₈

        read-seven : Labels.Reads (compGroupHom up₇ p)
        read-seven = Labels.By.With.Along.reads c₈ h 3 period read-eight c₇ E₇ b₇ (λ _ x _ → m₇ x) (λ _ x _ → h₇ x)

  private module NineteenChartReader where
    -- A common coordinate system for the dyadic parts on S⁷ through S¹⁰.
    -- Each label is read by stabilization and has a unique dyadic lift.
    open import Cubical.Data.Nat using (ℕ; _^_)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.MorphismProperties using
      (compGroupHom; compGroupEquiv; isInjective→isMono)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import ThreeByThree using (send; Period)
    open import FiniteKernelLift using () renaming (chart to family)
    open import OddSphereFiniteness using (module Odd)
    open import DyadicScale using (doubles)
    open import NineteenExponent using (A; module P)
    open import NineteenExactAxis using (module M; i; j)
    open import BarSigmaOrder using (X)
    import NineteenMarked as Mark
    import BarSigmaChoice as Short

    open import CyclicDyadic using (module Powers)
    open import NineteenExponent using () renaming (exponent to eight)

    abstract
      exponent : (x : fst A) → Period 8 A x
      exponent x = Powers.read A 3 x ∙ eight x

    module Marked {G : Group₀} (c : Comm G) (up : GroupHom G X)
        (proof : Labels.Reads (compGroupHom up P.binary)) where
      read = compGroupHom up P.binary
      module Reader = Labels.By.With c read 3 exponent proof using (chart; h; mono; period; value)
      open Reader public using (period)

      chart : GroupEquiv M.C (Torsion.group G c 8)
      chart = compGroupEquiv Mark.chart Reader.chart

      class : fst M.C → fst G
      class x = fst (fst (fst chart) x)
      ξ = class i
      σ̄ = class j

      abstract
        stable : (v : fst M.C) → fst up (class v) ≡ fst P.put (fst (fst Mark.chart) v)
        stable v = sym (P.read (fst up (class v)) T.∣ 3 , doubles X 3 (fst up (class v)) ∙ send {n = 8} up (class v) (snd (fst (fst chart) v)) ∣₁)
          ∙ cong (fst P.put) (Reader.value (fst (fst Mark.chart) v))

        first : fst up ξ ≡ Mark.ξ
        first = stable i ∙ cong (fst P.put) Mark.first ∙ Mark.read

        second : fst up σ̄ ≡ Short.σ̄
        second = stable j ∙ cong (fst P.put) Mark.second ∙ Short.read

      module Pull {V : Group₀} (t : Comm V) (E : GroupHom V G)
          (step : Labels.Reads (compGroupHom E read)) where
        module S = Labels.By.With t (compGroupHom E read) 3 exponent step using (chart; value)
        abstract
          suspends : (x : fst M.C) → fst E (fst (fst (fst S.chart) (fst (fst Mark.chart) x))) ≡ class x
          suspends x =
            let v = fst (fst Mark.chart) x
                z = fst (fst S.chart) v in
            cong fst (isInjective→isMono Reader.h Reader.mono
              {x = fst E (fst z) , send {n = 8} E (fst z) (snd z)} {y = fst (fst chart) x}
              (S.value v ∙ sym (Reader.value v)))

  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; compGroupEquiv; isInjective→isMono)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (send; Period)
  open import FiniteKernelLift using () renaming (chart to family)
  open import OddSphereFiniteness using (module Odd)
  open import DyadicScale using (doubles)
  open import NineteenEightLift using (A₇; A₈; A₉; c₇; c₈; E₈)
  open import NineteenOctonionStep using (E₇)
  open import NineteenNineBoundary using (E₉)
  open import NineteenTenBoundary using () renaming (A to A₁₀)
  open import NineteenTenLower using (c₁₀; long; short; module B; bounded)
    renaming (read to read₁₀; period to exponent)
  open import NineteenExponent using (A; module P)
  open import NineteenExactAxis using (module M; i; j)
  open import BinaryBounds using (Upper)
  open import NineteenTenLong using () renaming (up to up₁₀)
  import EighteenOrders as Old
  import EighteenEightBound as Old₈
  import EighteenNineBound as Old₉
  import EighteenTenBound as Old₁₀
  import EighteenLowerBounds as Bounds
  import NineteenEightLift as Eight
  import NineteenNineLift as Nine
  import NineteenNineBoundary as K
  import NineteenOctonionStep as Step
  import NineteenMarked as Mark
  import BarSigmaChoice as Short

  open NineteenChartReader using (module Marked)

  module Core = NineteenBinaryCore using (module Lower; module Pair; Hit; c₉)
  private
    abstract
      lift-nine : Core.Hit E₉
      lift-nine = Nine.With.lift Old.Counts.X.nine (Old₉.image Old₁₀.upper)

      lift-eight : Core.Hit E₈
      lift-eight = Eight.lift Old.Counts.X.eight (Old₈.R.via 16 Bounds.nine)

  module Given (size : Upper {A₁₀} 16 c₁₀) where
    private
      module Top = Core.Pair.Given read₁₀ Mark.chart exponent long short bounded size using (read-ten)
      module Low = Core.Lower up₁₀ P.binary exponent Top.read-ten
        (Odd.bounded 3 18) K.injective lift-nine Eight.finite Eight.mono lift-eight
        (Odd.bounded 2 18) Step.mono Step.onto using (read-eight; read-nine; read-seven; up₇; up₈; up₉)

    module S₁₀ = Marked c₁₀ up₁₀ Top.read-ten
    module S₉ = Marked Core.c₉ Low.up₉ Low.read-nine
    module S₈ = Marked c₈ Low.up₈ Low.read-eight
    module S₇ = Marked c₇ Low.up₇ Low.read-seven

open import NineteenUpperAscent using (eleven)
open import NineteenTenAscent using (upper)
open NineteenBinaryChain using (module Given)

open Given (upper eleven) public
