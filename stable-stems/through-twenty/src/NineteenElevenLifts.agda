{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenElevenLifts where

-- The two stable binary generators already have the right orders
-- at S¹¹. For ξ use the last period of ⟨4ρ₂,8,3ν⟩. For σ̄ use the
-- middle period of ⟨σ²,η,ν⟩. Both desuspend with a minus sign.

open import Cubical.Foundations.Prelude

private module NineteenElevenSymbols where
  -- The two types of Toda symbol at S¹¹. The right entries
  -- range over the entire third stem, so the same product
  -- vanishing removes the first indeterminacy for both symbols.

  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import ThreeByThree using (Period)
  import HigherStems.Toda as Toda

  private module TodaEntryPeriod where
    -- A determinate Toda bracket inherits the period of its last
    -- entry. It also inherits the middle period if degree maps commute
    -- with the last entry. Both claims compare x with (1+k)x.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import HigherStems.ScalarComposition using (degree; source-degree)
    open import HigherStems.SuspendedDegree using (ordinary-source-degree)
    import HigherStems.TodaNaturality as Natural
    import TodaLifting
    open ST using (∣_∣₂)

    private
      module Law (G : Group₀) (k : ℕ) (x : fst G) where
        module A = GroupStr (snd G)
        abstract
          fix : Period k G x → pos (suc k) ℤ[ G ]· x ≡ x
          fix e = cong (x A.·_) e ∙ A.·IdR x

          period : pos (suc k) ℤ[ G ]· x ≡ x → Period k G x
          period e = GroupTheory.·CancelL G x (e ∙ sym (A.·IdR x))

    module At {n : ℕ} {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) where
      module K = Toda.Bracket f g h
      X = π'Gr (suc n) D

      module AtDegree (k : ℕ) where
        d = degree n (suc k)
        module P = Natural.Pre f g h d
        abstract
          same : K.Independent → ((y : fst X) → P.Target.Member y → K.Member y) →
            (x : fst X) → K.Member x → Period k X x
          same unique back x m = Law.period X k x (sym (scale x) ∙
            cong fst (K.candidate-is-prop unique (_ , back _ (P.member x m)) (x , m)))
            where
            scale : (y : fst X) → P.class-map y ≡ pos (suc k) ℤ[ X ]· y
            scale = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree n (suc k))

          last : K.Independent → Period k (π'Gr n B) ∣ h ∣₂ →
            (x : fst X) → K.Member x → Period k X x
          last unique e = same unique (Natural.SameRightClass.member f g (h ∘∙ d) h
            (source-degree n (suc k) h ∙ Law.fix (π'Gr n B) k ∣ h ∣₂ e))

    module Middle {m n : ℕ} {C D : Pointed₀} (f : C →∙ D) (g : S₊∙ (suc m) →∙ C)
      (h : S₊∙ (suc n) →∙ S₊∙ (suc m)) (k : ℕ) where
      open At f g h
      open AtDegree k
      u = degree m (suc k)
      module Q = Natural.SameRightClass f g (h ∘∙ d) (u ∘∙ h)
      module R = TodaLifting.Right f g u h
      abstract
        middle : K.Independent → ∣ h ∘∙ d ∣₂ ≡ ∣ u ∘∙ h ∣₂ → Period k (π'Gr m C) ∣ g ∣₂ →
            (x : fst X) → K.Member x → Period k X x
        middle unique slide e = same unique back
          where
          eq : ∣ g ∘∙ u ∣₂ ≡ ∣ g ∣₂
          eq = source-degree m (suc k) g ∙ Law.fix (π'Gr m C) k ∣ g ∣₂ e
          back : (y : fst X) → P.Target.Member y → K.Member y
          back y b = T.rec T.squash₁ (λ p → subst (λ v → Toda.Bracket.Member f v h y) p
            (R.member y (Q.member slide y b))) (Iso.fun ST.PathIdTrunc₀Iso eq)

  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.HITs.Susp.Base using (suspFun∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import HigherStems.ScalarComposition using (source-degree)
  open import StableStems.ClassicalLow using (first)
  open import StableStems.Range using (module Stem)
  open import StemSeven.Cyclic120 using (module Chart)
  import HigherStems.TodaNullVariation as Variation
  import ReflectedDegree
  module Periods = TodaEntryPeriod
  open ST using (∣_∣₂)
  open IsGroupHom

  X = π'Gr 29 (S₊∙ 11)
  private
    e = Stem.step 3 21
    abstract
      mono : isInjective (ReflectedDegree.At.E 28 25)
      mono x t = sym (retEq (fst e) x) ∙ cong (invEq (fst e)) (t ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) _
    module R = ReflectedDegree.At.Given 28 25 mono

  module Given (fourth : isContr (fst (Stem.G 4 20))) (fifth : isContr (fst (Stem.G 5 18)))
    (product : (f : S₊∙ 27 →∙ S₊∙ 11) (y : π' 30 (S₊∙ 27)) → isInKer (π'∘∙Hom 29 f) y) where

    module Long (f : S₊∙ 26 →∙ S₊∙ 11) (g : S₊∙ 26 →∙ S₊∙ 26) (h : S₊∙ 29 →∙ S₊∙ 26) where
      module K = Toda.Bracket f g h
      abstract
        independent : K.Independent
        independent = Variation.For.independent f g h (λ u → product u ∣ suspFun∙ (fst h) ∣₂)
          (λ v → cong (fst (π'∘∙Hom 29 f)) (isContr→isProp fourth ∣ v ∣₂ (1π' 30))
            ∙ pres1 (snd (π'∘∙Hom 29 f)))

        period : Period 8 (Stem.G 3 21) ∣ h ∣₂ → (x : fst X) → K.Member x → Period 8 X x
        period = Periods.At.AtDegree.last f g h 8 independent

    module Short (f : S₊∙ 25 →∙ S₊∙ 11) (g : S₊∙ 26 →∙ S₊∙ 25) (h : S₊∙ 29 →∙ S₊∙ 26) where
      module K = Toda.Bracket f g h
      abstract
        independent : K.Independent
        independent = Variation.For.independent f g h (λ u → product u ∣ suspFun∙ (fst h) ∣₂)
          (λ v → cong (fst (π'∘∙Hom 29 f)) (isContr→isProp fifth ∣ v ∣₂ (1π' 30))
            ∙ pres1 (snd (π'∘∙Hom 29 f)))

        period : (x : fst X) → K.Member x → Period 2 X x
        period = Periods.Middle.middle f g h 2 independent
          (source-degree 28 3 h ∙ sym (R.scale 3 h)) (Chart.period 1 _ (first 22) ∣ g ∣₂)

private module SixteenUnstableNu where
  -- All products in bidegree (16,3) already vanish at S¹¹.

  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Morphisms
  open import StableStems.Range using (module Stem)

  private module NineteenEtaRhoNu where
    -- For every ρ ∈ π₂₈(S¹³), the product ρν has trivial Hopf
    -- invariant, trivial η multiple and trivial stable image. The
    -- double suspension test therefore gives η₁₂ρν = 0 on S¹².

    open import Cubical.Data.Int.Base using (pos)
    open import LowProducts using (η)
    open import StemSeven.Cyclic120 using (module Chart)

    private module EighteenThirteenEta where
      -- A simultaneous zero of H₁₃ and right multiplication by η lies
      -- in the double suspension image, hence has order dividing four.
      -- Its last stable coordinate then tests left multiplication by η.
      import Cubical.HITs.PropositionalTruncation as T
      open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
      open import StableStems.ClassicalLow using (first)
      open import StemThree.TwoPrimaryReadout using (multiply)
      open import ThreeByThree using (send; Period)
      open import EighteenMiddleColumns using (H₁₃; thirteen)
      open import EighteenTwelveDouble using (A₁₂; A₁₃; E₁₂)
      open import EighteenTwelveEta using (through; by-η)
      open import EighteenTwelvePrimitive using (double-period)
      open import EighteenTwelveLast using (r; w; last; two)
      open import EighteenRimIntegral using (thirty-one-thirteen)
      import FourthPowerDetection
      import ReflectedDegree

      left = π'∘∙Hom 30 (η 9)
      Y = π'Gr 30 (S₊∙ 12)
      private
        module D = ReflectedDegree.At.Given 30 12 thirteen
        module Q = FourthPowerDetection.Detected thirty-one-thirteen r (fst E₁₂ w)
          (send {n = 4} E₁₂ w (multiply A₁₂ w 2 2 ∙ cong (pos 2 ℤ[ A₁₂ ]·_) two ∙ rUnitℤ· A₁₂ (pos 2))) last

      abstract
        killed : (x : fst A₁₃) → Period 2 Y (fst left x)
        killed = D.killed 2 (η 9) (Chart.period 1 (Stem.G 1 9) (first 9) _)

        criterion : (x : fst A₁₃) → isInKer H₁₃ x → isInKer by-η x → isInKer r x → isInKer left x
        criterion x a b z = Q.kernel left killed x
          (T.rec (ST.squash₂ _ _) (λ { (v , t) → subst (Period 4 A₁₃) t (double-period v) })
            (through x a b)) z

    open import Cubical.Foundations.Pointed
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StableStems.Vanishing using (fourth-stem)
    open import MarkedSixth using (sixth-stem)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import SpectrumDescent using (outer)
    open import FifteenUpperKernel using (B₁₃)
    open import FifteenTwelfthPassage using (period; H; module J)
    open import FourteenTwelfthColumn using (module U)
    open import EighteenTwelveDouble using (A₁₃)
    open import EighteenTwelveLast using (r; module Given)
    open import EighteenMiddleColumns using (H₁₃; module Twelve)
    open import EighteenTwelveEta using (by-η)
    open EighteenThirteenEta using (left; criterion)
    open import FifteenNuProducts using (module Maps)
    import StemSeven.EtaPre as Pre
    import StemThree.TwoPrimaryReadout
    import NuStarPrimary
    import NuStarSuspension
    import JamesInvariant
    import RightSuspension
    open ST using (∣_∣₂)
    open IsGroupHom

    module By (g : S₊∙ 28 →∙ S₊∙ 25) where
      module N = JamesInvariant.With 10 24 (7 , refl) (6 , refl) g (4 , refl) (3 , refl)
      module B = RightSuspension.Along 26 29 12 (raise 27 24 2 g)
      right = B.by
      private
        pre = Pre.With.At.by g (S₊∙ 23)
        v = raise 27 24 3 g
        U₀ = π'Gr 31 (S₊∙ 28)
        module V = Chart 1 Twelve.Z (sixth-stem 15)
        up = iterate 30 12 33
        module A = NuStarPrimary.P
        test = Given.detector

        abstract
          hopf : (x : fst B₁₃) → isInKer H₁₃ (fst right x)
          hopf x =
            let u , e = U.divide 1 12 refl (fst H x) (period x)
                z = fst pre u
                p = V.period z
            in N.natural x ∙ cong (fst pre) (sym e) ∙ homPresℤ· pre u (pos 12)
              ∙ StemThree.TwoPrimaryReadout.multiply Twelve.Z z 6 2
              ∙ cong (pos 6 ℤ[ Twelve.Z ]·_) p ∙ rUnitℤ· _ (pos 6)

          eta-zero : (x : fst B₁₃) → isInKer by-η (fst right x)
          eta-zero = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            cong ∣_∣₂ (∘∙-assoc f v (η 28)) ∙ cong (fst (π'∘∙Hom 31 f))
              (isContr→isProp (fourth-stem 22) ∣ v ∘∙ η 28 ∣₂ (1π' 32))
              ∙ pres1 (snd (π'∘∙Hom 31 f))

          stable : (x : fst B₁₃) → isInKer up (fst right x)
          stable = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            Post.natural 30 27 12 f 33 ∣ v ∣₂ ∙ Maps.fifteen-three (raise 27 12 33 f) _

          last : (x : fst B₁₃) → isInKer r (fst right x)
          last x = cong (fst test) (cong (fst A.binary)
            (sym (NuStarSuspension.through (fst (outer 29 12 4) (fst right x))) ∙ stable x)
            ∙ pres1 (snd A.binary)) ∙ pres1 (snd test)

      abstract
        zero : (x : fst B₁₃) → isInKer left (fst right x)
        zero x = criterion (fst right x) (hopf x) (eta-zero x) (last x)

        after : (x : fst B₁₃) → isInKer (Pre.With.At.by (raise 27 24 2 g) (S₊∙ 12))
          (fst (π'∘∙Hom 27 (η 9)) x)
        after = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (∘∙-assoc (η 9) f v) ∙ zero ∣ f ∣₂

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import SuspensionComposition using (raise; iterate)
  open import SixteenLeftEta using (onto-left)
  open import SixteenLowerPassage using (A₁₁; E₁₁)
  open import NineteenElevenColumn using (injective)

  import RightSuspension
  open ST using (∣_∣₂)

  module By (g : S₊∙ 28 →∙ S₊∙ 25) where
    module A = RightSuspension.Along 25 28 10 (raise 27 24 1 g)
    abstract
      zero : (x : fst A₁₁) → isInKer A.by x
      zero x = injective _ (A.natural 1 x ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (fst (A.after 1)) (sym t) ∙ NineteenEtaRhoNu.By.after g v }) (onto-left (fst E₁₁ x)))

  private
    E = compGroupEquiv (Stem.step 3 20) (Stem.step 3 21)

  abstract
    product : (f : S₊∙ 27 →∙ S₊∙ 11) (y : π' 30 (S₊∙ 27)) → isInKer (π'∘∙Hom 29 f) y
    product f y = cong (fst (π'∘∙Hom 29 f)) (sym (secEq (fst E) y)) ∙ test (invEq (fst E) y)
      where
      test : (z : π' 28 (S₊∙ 25)) → isInKer (π'∘∙Hom 29 f) (fst (fst E) z)
      test = ST.elim (λ _ → ST.isSetPathImplicit) λ g → By.zero g ∣ f ∣₂

import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import SuspensionComposition using (iterate)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import HopfWitnesses using (η₆₀; ν₆₁)
import RhoNuBracket
module Choice = RhoNuBracket.Choice
import StableStems.Range
open RhoNuBracket.Entry using (eight; β)
import BarSigmaChoice as Short
open import BarSigmaAxis using (sq)
open import ThreeByThree using (Period)
import TodaIndeterminacy
import TodaCongruence as C
import DeterminateTodaDescent as Lift

open NineteenElevenSymbols using (X)
open import NineteenElevenEntries

up = iterate 29 10 35

private
  module A = NineteenElevenSymbols.Given (fourth-stem 20) (fifth-stem 18) SixteenUnstableNu.product
  module L = Lift.At 28 25 25 10 (fst rho-down) (fst eight-down) (fst beta-down)
  module U = L.From 35
  module M = Lift.At 28 25 24 10 square (fst eta-down) (fst nu-down)
  module V = M.From 35
  module B = TodaIndeterminacy.Spheres sq η₆₀ ν₆₁

  abstract
    ξ-witness : T.∥ L.Witness ∥₁
    ξ-witness = T.rec T.squash₁ (λ { (f , p , m) → U.obtain mono third f eight β
      (snd rho-down ∙ sym p) (snd eight-down) (snd beta-down) Choice.ξ m }) Choice.member

    ξ-stable : U.Identifies Choice.ξ
    ξ-stable f g h p q r y m = sym (Choice.computes f (p ∙ snd rho-down) y
      (C.At.respects f f g eight h β refl (q ∙ snd eight-down) (r ∙ snd beta-down) y m))

    σ-witness : T.∥ M.Witness ∥₁
    σ-witness = V.obtain mono trivial sq η₆₀ ν₆₁
      square-up (snd eta-down) (snd nu-down) Short.σ̄ (transport (B.agree _) Short.member)

    σ-stable : V.Identifies Short.σ̄
    σ-stable f g h p q r y m = Short.unique y (transport (sym (B.agree y))
      (C.At.respects f sq g η₆₀ h ν₆₁ (p ∙ square-up) (q ∙ snd eta-down) (r ∙ snd nu-down) y m))

  module First = L.Chosen (λ f g h _ _ _ → A.Long.independent f g h) ξ-witness
  module Second = M.Chosen (λ f g h _ _ _ → A.Short.independent f g h) σ-witness

ξ₁₁ = First.negative
σ̄₁₁ = Second.negative

abstract
  ξ-up : fst up ξ₁₁ ≡ Choice.ξ
  ξ-up = First.Odd.image 17 _ ξ-stable

  σ-up : fst up σ̄₁₁ ≡ Short.σ̄
  σ-up = Second.Odd.image 17 _ σ-stable

  order-eight : Period 8 X ξ₁₁
  order-eight = First.period-negative 8 λ f g h _ _ r →
    A.Long.period f g h (subst (Period 8 (StableStems.Range.Stem.G 3 21)) (sym r) beta-period)

  order-two : Period 2 X σ̄₁₁
  order-two = Second.period-negative 2 λ f g h _ _ _ → A.Short.period f g h

  long : isInIm up Choice.ξ
  long = T.∣ ξ₁₁ , ξ-up ∣₁

  short : isInIm up Short.σ̄
  short = T.∣ σ̄₁₁ , σ-up ∣₁
