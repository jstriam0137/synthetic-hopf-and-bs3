{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenSixthBinary where

-- The two axes on S⁶ have respective orders 32 and 8. They
-- suspend to σ̄ and ξ on S⁷. The normalized first axis halves
-- W₆σ², and its sixteenth multiple comes from the S⁵ involution.

open import Cubical.Foundations.Prelude

private module NineteenSixCoordinates where
  -- Compare both axes with the named classes on S⁷. The longer
  -- axis there is the suspension of the shorter axis here.

  private module NineteenSixShort where
    -- The unstable symbol ⟨ν₆,η₉,σ₁₀²⟩ stabilizes to the marked σ̄.
    -- Its sign is controlled at the bottom, before raising the symbol.

    open import Cubical.Foundations.Pointed

    private module BarSigmaReverse where
      -- Read the reversed stable bracket with its orientation. The swap
      -- negates the first entry and the output. The latter is an involution.
      open import Cubical.HITs.Susp using (suspFun∙)
      import Cubical.HITs.SetTruncation as ST
      import Cubical.HITs.PropositionalTruncation as T
      open import Cubical.Homotopy.Group.Base using (1π'; -π'; π'∘∙Hom)
      open import Cubical.Algebra.Group.Base using (GroupStr)
      open import Cubical.Algebra.Group.Morphisms
      open import Cubical.Algebra.Group.Properties using (module GroupTheory)
      open import SuspensionComposition using (S; raise)
      open import StableStems.Vanishing using (fourth-stem; fifth-stem)
      open import StablePrecomposition using (module StableRight)
      open import HopfWitnesses using (ν; η₆₀; ν₆₁)
      open import SuspendedEtaChain using (η₃)
      open import BarSigmaAxis using (sq)
      open import BarSigmaOrder using (X)
      import BarSigmaMirror
      import SixteenNuZero
      import SixteenNuInterchange
      import BarSigmaChoice as Short
      import IndexedSuspensions as I
      import StableIterate
      import TodaCongruence as C
      import TodaIndeterminacy
      import HigherStems.TodaNullVariation as Variation
      open ST using (∣_∣₂)

      d = raise 3 2 13 η₃
      s = raise 6 3 10 ν

      private
        module Upper = TodaIndeterminacy.Spheres sq η₆₀ ν₆₁
        module Swap = SixteenNuInterchange.At.Given ν SixteenNuZero.zero
        module Z = GroupStr (snd X)
        module P = GroupTheory X
        abstract
          zero : ∣ sq ∘∙ η₆₀ ∣₂ ≡ 1π' 61
          zero = T.rec (ST.squash₂ _ _) (λ { ((p , q) , _) → cong ∣_∣₂ p })
            (transport (Upper.agree _) Short.member)

          sign : Z.inv Short.σ̄ ≡ Short.σ̄
          sign = P.·CancelL Short.σ̄ (Z.·InvR _ ∙ sym Short.period)

      module At (a : S 27 →∙ S 13) where
        module M = BarSigmaMirror.At a d s
        open M
        open Target using (module R; module L; module Result)
        private
          pre = StableRight.precompose 14 35 (suspFun∙ (fst K)) (S 45)
          abstract
            q : D ≡ η₆₀
            q = sym (I.Maps.unpack 60 59 η₆₀ D (I.combine 3 2 13 44 η₃))

            r : G ≡ ν₆₁
            r = sym (I.Maps.unpack 63 60 ν₆₁ G (I.combine 6 3 10 47 ν))

            product : (g : S 64 →∙ S 48) → isInKer (π'∘∙Hom 64 H) ∣ g ∣₂
            product g = cong (ST.map (_∘∙ g)) (negative ∙ cong (-π' 48)
              (cong ∣_∣₂ (sym (I.Maps.unpack 48 45 _ _ (I.combine 6 3 10 32 ν)))))
              ∙ Swap.negative g

            independent : R.Independent
            independent = Variation.For.independent H E K
              (λ u → cong (fst pre) (isContr→isProp (fifth-stem 39) ∣ u ∣₂ (1π' 51))
                ∙ IsGroupHom.pres1 (snd pre)) product

        module Marked (p : F ≡ sq) where
          private
            abstract
              unique : (y : L.Classes) → L.Member y → y ≡ Short.σ̄
              unique y m = Short.unique y (transport (sym (Upper.agree y))
                (C.At.respects F sq D η₆₀ G ν₆₁ (cong ∣_∣₂ p) (cong ∣_∣₂ q) (cong ∣_∣₂ r) y m))

          abstract
            read : (x : R.Classes) → R.Member x → x ≡ Short.σ̄
            read x m = T.rec (ST.squash₂ _ _) (λ t →
              cong fst (R.candidate-is-prop independent (x , m) (Result.q t))
              ∙ sym (P.invInv _) ∙ cong Z.inv (sym (Result.law t) ∙ unique _ (snd (Result.p t))) ∙ sign)
              (compare (StableIterate.At.mono 45 30 14 refl 15) (fourth-stem 25)
                (cong ∣_∣₂ (cong₂ _∘∙_ p q) ∙ zero))

    private module TodaLeftSign where
      -- The sign of a first entry of period k+2 is immaterial when
      -- the suspended middle entry has period k. Slide k+1 across it.
      open import Cubical.Data.Nat.Base using (ℕ; suc)
      open import Cubical.Data.Int.Base using (pos)
      open import Cubical.HITs.Sn.Base using (S₊∙)
      open import Cubical.HITs.SetTruncation using (∣_∣₂)
      open import Cubical.Homotopy.Group.Base using (π'Gr)
      open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
      open import ThreeByThree using (Period)
      import TodaLeftMultiple
      import HigherStems.Toda as Toda

      module Power (G : Group₀) (k : ℕ) (x : fst G) where
        private module U = GroupStr (snd G)
        abstract
          minus : Period (suc k) G x → U.inv x ≡ pos k ℤ[ G ]· x
          minus p = sym (U.·IdR _) ∙ cong (U.inv x U.·_) (sym p)
            ∙ U.·Assoc _ _ _ ∙ cong (U._· (pos k ℤ[ G ]· x)) (U.·InvL x) ∙ U.·IdL _

          plus : Period k G x → pos (suc k) ℤ[ G ]· x ≡ x
          plus p = cong (x U.·_) p ∙ U.·IdR _

      module At {n m : ℕ} {A D : Pointed₀}
        (a f : S₊∙ (suc (suc n)) →∙ D) (g : S₊∙ (suc m) →∙ S₊∙ (suc n))
        (h : A →∙ S₊∙ (suc (suc m))) (k : ℕ) where
        G = π'Gr (suc n) D
        H = π'Gr (suc m) (S₊∙ (suc (suc n)))
        e = suspMap m g
        module U = Toda.Bracket a e h
        module V = Toda.Bracket f e h
        abstract
          send : ∣ a ∣₂ ≡ GroupStr.inv (snd G) ∣ f ∣₂ → Period (suc (suc k)) G ∣ f ∣₂ → Period k H ∣ e ∣₂ →
            (x : U.Classes) → U.Member x → V.Member x
          send s p q = TodaLeftMultiple.At.send a f g h (suc k) e
            (s ∙ Power.minus G (suc k) ∣ f ∣₂ p) (Power.plus H k ∣ e ∣₂ q)

    open import Cubical.Foundations.Isomorphism using (Iso)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr; -Π; -π')
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import SuspensionComposition using (S; raise; iterate)
    open import StableStems.Third using (third-stem)
    open import StableStems.ClassicalLow using (first)
    open import StableStems.SeventhRange using () renaming (projection to σ)
    open import StemSeven.Cyclic120 using (module Chart)
    open import PeriodCharts using (along; period)
    open import LowProducts using (ν; η)
    open import HopfWitnesses using () renaming (ν to ν₄; σ to σ₈)
    open import SuspendedEtaChain using (η₃)
    open import SuspensionThrough using (from-below; split)
    open import ReadSuspensions using (on-map)
    open import NineteenSixToda using (h; suspended; module Bracket)
    module Mirror = BarSigmaReverse
    import BarSigmaAxis as ShortAxis
    import BarSigmaChoice as Short
    import IndexedSuspensions as I
    import NineteenElevenEntries as Lower
    import TodaCongruence as C
    import StableTodaLift

    open ST using (∣_∣₂)

    up = iterate 24 5 40
    private
      a = raise 23 9 4 h
      module A = Mirror.At a
      open A.M
      u = -Π (ν 1)
      module B = TodaLeftSign.At (ν 1) u (η 5) h 22
      module Raise = StableTodaLift.Raise u (η 6) h
      module I₆ = GroupTheory (π'Gr 8 (S 5))
      R₁ = raise 8 5 40 u
      R₂ = raise 9 8 40 (η 6)
      R₃ = raise 23 9 40 h

      abstract
        sign : (x : Bracket.Classes) → Bracket.Member x → B.V.Member x
        sign = B.send (sym (I₆.invInv ∣ ν 1 ∣₂)) (Chart.period 23 _ (third-stem 1) ∣ u ∣₂)
          (along 22 (first 6) (period 1 11) ∣ η 6 ∣₂)

        left : ∣ R₁ ∣₂ ≡ ∣ H ∣₂
        left = sym (on-map 8 5 40 u)
          ∙ IsGroupHom.presinv (snd (iterate 8 5 40)) ∣ ν 1 ∣₂
          ∙ cong (-π' 48) (on-map 8 5 40 (ν 1)
            ∙ cong ∣_∣₂ (sym (I.Maps.unpack 48 45 _ _ (I.combine 6 3 2 40 ν₄))
              ∙ I.Maps.unpack 48 45 _ _ (I.combine 6 3 10 32 ν₄)))
          ∙ sym negative

        mid : R₂ ≡ E
        mid = sym (I.Maps.unpack 49 48 _ _ (I.combine 3 2 6 40 η₃))
          ∙ I.Maps.unpack 49 48 _ _ (I.combine 3 2 13 33 η₃)

        last : R₃ ≡ K
        last = I.Maps.unpack 63 49 _ _ (I.combine 23 9 4 36 h)

        raised : ∣ F ∣₂ ≡ ∣ ShortAxis.sq ∣₂
        raised = cong ∣_∣₂ (sym (I.Maps.unpack 59 45 _ _ (I.combine 23 9 4 32 h)))
          ∙ sym (on-map 23 9 36 h) ∙ I.Classes.unpack 59 45 _ _ (split 23 9 1 35 ∣ h ∣₂)
          ∙ cong (fst (iterate 24 10 35)) (suspended ∙ cong ∣_∣₂ (cong₂ _∘∙_
            (I.Maps.unpack 17 10 (σ 2) _ (from-below 7 2 σ₈))
            (I.Maps.unpack 24 17 (σ 9) _ (from-below 7 9 σ₈))))
          ∙ Lower.square-up

        member : (x : Bracket.Classes) → Bracket.Member x → Target.R.Member (fst up x)
        member x p = C.At.respects R₁ H R₂ E R₃ K left (cong ∣_∣₂ mid) (cong ∣_∣₂ last)
          (fst up x) (Raise.even 20 x (sign x p))

    abstract
      stabilizes : (x : Bracket.Classes) → Bracket.Member x → fst up x ≡ Short.σ̄
      stabilizes x p = T.rec (ST.squash₂ _ _) (λ t → A.Marked.read t (fst up x) (member x p))
        (Iso.fun ST.PathIdTrunc₀Iso raised)

  open import Cubical.Data.Nat using (ℕ; _^_)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import ThreeByThree using (send; Period)
  open import SuspensionComposition using (iterate)
  open import SuspensionThrough using (split)
  open import NineteenMiddleBinary using (module S₇)
  open import NineteenExactAxis using (i; j)
  open import NineteenExponent using (module P)
  open import NineteenSixExact using (A₅; A₆; E₅)
  open import NineteenLowUpper using (A₇)
  open import NineteenSixBound using (E₆)
  open import NineteenSixOrder using (Long)
  open import NineteenSixToda using (module Bracket)
  open NineteenSixShort using (up; stabilizes)
  import NineteenMarked
  import NineteenFifthBinary as Five
  import NineteenSixChart as Six
  import IndexedSuspensions as I

  private
    read = iterate 28 9 36
    step = iterate 24 5 4

    abstract
      identified : (g : fst A₆) (y : fst A₇) (n : ℕ) → Period (2 ^ n) A₆ g → Period 8 A₇ y →
        fst up g ≡ fst read (fst (iterate 25 6 3) y) → fst E₆ g ≡ y
      identified g y n p q e = cong fst (isInjective→isMono S₇.Reader.h S₇.Reader.mono
        {fst E₆ g , S₇.period n _ (send {n = 2 ^ n} E₆ g p)} {y , q}
        (cong (fst P.binary) (sym (I.Classes.unpack 64 45 (fst up g)
          (fst read (fst step g)) (split 24 5 4 36 g)) ∙ e)))

  short = fst E₅ Five.long

  abstract
    stable-short : fst up short ≡ NineteenMarked.ξ
    stable-short = sym (I.Classes.unpack 64 45
      (fst (iterate 23 4 41) Five.long) (fst up short) (split 23 4 1 40 Five.long))
      ∙ Five.stabilizes

    to-ξ : fst E₆ short ≡ S₇.ξ
    to-ξ = identified short S₇.ξ 3 (send {n = 8} E₅ Five.long (fst Five.Axis.order))
      (snd (fst (fst S₇.chart) i)) (stable-short ∙ sym S₇.first)

  module Axis (x : fst A₆) (m : Bracket.Member x) (l : Long x) where
    open Six.From.Pair S₇.chart S₇.period x Five.long l Five.Axis.order public
      using (chart; second; exponent) renaming (initial to first)
    stable-long = stabilizes x m
    abstract
      to-σ̄ : fst E₆ x ≡ S₇.σ̄
      to-σ̄ = identified x S₇.σ̄ 5 (fst l)
        (snd (fst (fst S₇.chart) j)) (stable-long ∙ sym S₇.second)

private module NineteenSixSelection where
  -- A specified point of the bracket ⟨ν₆,η₉,σ²₁₀⟩.

  private module SelectedBinaryValue where
    -- A chosen component of the first input and a family of indistinguishable
    -- choices of the second input determine a point in the image.
    open import Cubical.Data.Sigma using (_×_)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST

    module At {P Q X Y : Type₀} (f : P × Q → Y) (s : isSet Y) (component : ST.∥ P ∥₂)
      (r : X → Q) (w : T.∥ X ∥₁)
      (same : (z : P) (u v : X) → f (z , r u) ≡ f (z , r v)) where
      Member : Y → Type₀
      Member y = T.∥ Σ[ a ∈ P × Q ] f a ≡ y ∥₁

      private
        choose : P → T.∥ X ∥₁ → Y
        choose z = T.rec→Set s (λ p → f (z , r p)) (same z)
        value : ST.∥ P ∥₂ → Y
        value = ST.rec s (λ z → choose z w)
        abstract
          hit : (p : ST.∥ P ∥₂) → Member (value p)
          hit = ST.elim (λ _ → isProp→isSet T.squash₁) λ z →
            T.rec T.squash₁ (λ p → T.∣ (z , r p) ,
              cong (choose z) (T.squash₁ T.∣ p ∣₁ w) ∣₁) w

      abstract
        chosen : Σ[ x ∈ Y ] Member x
        chosen = value component , hit component

  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  open import Cubical.Data.Fin.Base using (Fin)
  open import StableStems.Range using (module Stem)

  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import NineteenSixExact using (A₆)
  open import NineteenSixOrder using (Long)
  open import NineteenSixSaturation using (d)
  open import NineteenSixToda using (module Bracket)
  open import NineteenSixLeft using (component)
  open import NineteenTraceKernel using (Suspended)
  import NineteenSixTodaOrder as Order
  import NineteenTraceSelection as Select
  import SixteenMarked

  private
    module A = GroupStr (snd A₆)
    module With (suspended : Suspended) (labels : fst (Stem.G 16 3) ≃ Fin 4) where
      module M = Select.At labels
      module V = SelectedBinaryValue.At {P = Bracket.LeftNull} {Q = Bracket.RightNull}
        {X = M.Selected} {Y = fst A₆} Bracket.value A.is-set component
        fst M.attained (M.same suspended)
      abstract
        chosen : Bracket.Candidate
        chosen = V.chosen

  module Given (suspended : Suspended) where
    private
      pair : Bracket.Candidate
      pair = With.chosen suspended (compEquiv (invEquiv (fst (SixteenMarked.stable 3)))
        (isoToEquiv (Iso-Fin×Fin-Fin· {2} {2})))

    generator : fst A₆
    generator = fst pair

    abstract
      member : Bracket.Member generator
      member = snd pair

      order : isInjective d → Long generator
      order mono = Order.order mono generator member

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import NineteenFifthMono using (mono)
open import NineteenFourthLower using (five)
open import NineteenFifthSquare using (suspended)
open import NineteenSixSaturation using (monic)
open import NineteenSixExact using (A₆; E₅)
open import NineteenSixTodaHalf using (w)
open import NineteenSixTodaOrder using (top)
open NineteenSixCoordinates public using (short; stable-short; to-ξ)

import NineteenSixNormalization

import NineteenFifthBinary as Five

private
  module Raw = NineteenSixSelection.Given suspended
  module Marked = NineteenSixNormalization.At (monic mono five Five.Upper.seven)
    Raw.generator Raw.member

long = Marked.generator
member = fst Marked.marked
period = Five.period-six

open NineteenSixCoordinates.Axis long member Marked.long public
  using (chart; first; second; stable-long; to-σ̄; exponent)

abstract
  double : pos 2 ℤ[ A₆ ]· long ≡ w
  double = snd Marked.marked

  midpoint : pos 16 ℤ[ A₆ ]· long ≡ fst E₅ Five.short
  midpoint = top long member ∙ sym (snd Five.choice)
