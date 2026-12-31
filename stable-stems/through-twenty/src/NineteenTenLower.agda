{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenTenLower where

-- The two stable axes give sixteen dyadic classes downstairs.
-- Finiteness lets us remove the odd components from arbitrary lifts.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module NineteenTenShort where
  -- A desuspension of σ̄.  The reversed bracket starts with −ν,
  -- so its last entry σ² only has to descend as far as S¹⁴.

  open import Cubical.Foundations.Pointed
  import Cubical.HITs.SetTruncation as ST
  import StableIterate
  import TodaImageLift
  import BarSigmaMirror

  private module NineteenMirrorDescent where
    -- The two relevant products in the reversed symbol vanish.
    -- Its adjacent composites reflect from the stable range at
    -- S¹⁰ and S¹³, respectively.
    open import Cubical.HITs.Susp using (suspFun∙)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import SuspensionComposition using (S; iterate)
    open import StablePrecomposition using (module StableRight)
    open import ReadSuspensions using (on-map)
    import HigherStems.TodaNullVariation as Variation
    open ST using (∣_∣₂)

    module At (a : S 27 →∙ S 13) (d : S 16 →∙ S 15) (s : S 16 →∙ S 13) where
      open BarSigmaMirror.At a d s
      open Target using (module L; module R; module Result)
      up = iterate 28 9 36
      module A = GroupStr (snd (π'Gr 28 (S 9)))

      module Under (thirteen : isInjective (iterate 27 12 36))
          (fourth : isContr (π' 14 (S 9))) (fifth : isContr (π' 51 (S 45)))
          (product : (g : S 64 →∙ S 48) → isInKer (π'∘∙Hom 64 H) ∣ g ∣₂) where
        private
          module P = TodaImageLift.At 27 13 12 9
          module Step = P.By.Given 36 (P.even 18) (λ x _ → isContr→isProp fourth x _) thirteen
          pre = StableRight.precompose 14 35 (suspFun∙ (fst K)) (S 45)
          abstract
            independent : R.Independent
            independent = Variation.For.independent H E K
              (λ u → cong (fst pre) (isContr→isProp fifth ∣ u ∣₂ (1π' 51)) ∙ IsGroupHom.pres1 (snd pre)) product

            reverse : (z : R.Candidate) → isInIm up (fst z)
            reverse z = Step.image H E K
              (StableIterate.At.onto 12 9 5 refl 36 _)
              (StableIterate.At.onto 13 12 10 refl 36 _)
              T.∣ ∣ a ∣₂ , on-map 27 13 36 a ∣₁ (fst z) (snd z)
              (λ y m → cong fst (R.candidate-is-prop independent (y , m) z))

        abstract
          image : (z : L.Classes) → ((y : L.Classes) → L.Member y → y ≡ z) →
            isContr (π' 35 (S 30)) → ∣ F ∘∙ D ∣₂ ≡ 1π' 61 → isInIm up z
          image z unique trivial p = T.rec T.squash₁ (λ t → T.map
            (λ { (v , e) → A.inv v , IsGroupHom.presinv (snd up) v
              ∙ cong Target.X.M.inv e ∙ sym (Result.law t) ∙ unique _ (snd (Result.p t)) })
            (reverse (Result.q t))) (compare (StableIterate.At.mono 45 30 14 refl 15) trivial p)

  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; -π'; π'∘∙Hom)
  open import SuspensionComposition using (S; iterate; raise)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  open import HopfWitnesses using (ν; η₆₀; ν₆₁)
  open import SuspendedEtaChain using (η₃)
  open import BarSigmaAxis using (sq)
  open import SuspensionThrough using (split)
  import FifteenThroughThirteen as Fifteen
  import NineteenElevenEntries as Lower
  import SixteenNuZero
  import SixteenNuInterchange
  import BarSigmaChoice as Short
  import IndexedSuspensions as I
  import TodaCongruence as C
  import TodaIndeterminacy

  open ST using (∣_∣₂)

  up = iterate 28 9 36
  private
    module Upper = TodaIndeterminacy.Spheres sq η₆₀ ν₆₁
    module Swap = SixteenNuInterchange.At.Given ν SixteenNuZero.zero
    d = raise 3 2 13 η₃
    s = raise 6 3 10 ν

    abstract
      mono : isInjective (iterate 27 12 36)
      mono x p = let e = fst Fifteen.stable in
        sym (retEq e x) ∙ cong (invEq e)
          (StableIterate.At.mono 31 16 0 refl 32 (fst e x)
            (sym (I.Classes.unpack 63 48 _ _ (split 27 12 4 32 x)) ∙ p)
          ∙ sym (IsGroupHom.pres1 (snd Fifteen.stable))) ∙ retEq e _

      zero : ∣ sq ∘∙ η₆₀ ∣₂ ≡ 1π' 61
      zero = T.rec (ST.squash₂ _ _) (λ { ((p , q) , _) → cong ∣_∣₂ p })
        (transport (Upper.agree _) Short.member)

      entries : isInIm (iterate 27 13 32) ∣ sq ∣₂
      entries = T.∣ fst (iterate 24 10 3) Lower.square ,
        sym (I.Classes.unpack 59 45 _ _ (split 24 10 3 32 Lower.square)) ∙ Lower.square-up ∣₁

    module At (a : S 27 →∙ S 13) (p : raise 27 13 32 a ≡ sq) where
      open BarSigmaMirror.At a d s
      abstract
        q : D ≡ η₆₀
        q = sym (I.Maps.unpack 60 59 η₆₀ D (I.combine 3 2 13 44 η₃))

        r : G ≡ ν₆₁
        r = sym (I.Maps.unpack 63 60 ν₆₁ G (I.combine 6 3 10 47 ν))

        product : (g : S 64 →∙ S 48) → isInKer (π'∘∙Hom 64 H) ∣ g ∣₂
        product g = cong (ST.map (_∘∙ g)) (negative ∙ cong (-π' 48)
          (cong ∣_∣₂ (sym (I.Maps.unpack 48 45 _ _ (I.combine 6 3 10 32 ν)))))
          ∙ Swap.negative g

        unique : (y : Target.L.Classes) → Target.L.Member y → y ≡ Short.σ̄
        unique y m = Short.unique y (transport (sym (Upper.agree y))
          (C.At.respects F sq D η₆₀ G ν₆₁ (cong ∣_∣₂ p) (cong ∣_∣₂ q) (cong ∣_∣₂ r) y m))

      module Proof = NineteenMirrorDescent.At.Under a d s mono (fourth-stem 4) (fifth-stem 39) product
      abstract
        image : isInIm up Short.σ̄
        image = Proof.image _ unique (fourth-stem 25) (cong ∣_∣₂ (cong₂ _∘∙_ p q) ∙ zero)

  abstract
    short : isInIm up Short.σ̄
    short = T.rec T.squash₁ (λ { (a , p) → At.image a p }) (TodaImageLift.Classes.realize 27 13 32 sq entries)

open import Cubical.Data.Nat using (suc; _+_; _·_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import CyclicDyadic using (module Powers)
open import OddSphereFiniteness using (module Odd)
open import BoundedSuspension using (Bounded)
open import BinaryAscent using (Lower)
open import ThreeByThree using (Period)
open import NineteenExponent using (A; module P; exponent)
open import NineteenTenBoundary using () renaming (A to A₁₀)
open import NineLetterFibre using (extension; module L)
import TenthComplete
import CyclicKernelMultiple
import NineteenNineLift as Nine
import NineteenMarked as Mark
import BarSigmaChoice as Short
import NineteenTenLong

import BinaryReach
import BinaryPairLower

c₁₀ = π'-comm 27 {A = S₊∙ 10}
read = compGroupHom NineteenTenLong.up P.binary
module B = BinaryPairLower.By c₁₀ read 6 0 Mark.chart

abstract
  bounded : Bounded A₁₀
  bounded = T.map2 (λ { (h , a) (n , t) → 5 + n · 6 ,
    CyclicKernelMultiple.extension Nine.J.E₉ (L.H h 27) (Nine.J.On.Exact.exact h a)
      (suc n) 6 t (Chart.period 5 _ (TenthComplete.stable 7)) })
    extension (Odd.bounded 3 18)

  long : isInIm read B.A.left
  long = T.map (λ { (v , t) → v , cong (fst P.binary) t ∙ sym Mark.first }) NineteenTenLong.long

  short : isInIm read B.A.right
  short = T.map (λ { (v , t) → v , cong (fst P.binary) t ∙ sym Mark.second }) NineteenTenShort.short

  period : (x : fst A) → Period 8 A x
  period x = Powers.read A 3 x ∙ exponent x

  ten : Lower {A₁₀} 16 c₁₀
  ten = B.result (BinaryReach.lift c₁₀ read 3 _ (period _) long bounded)
    (BinaryReach.lift c₁₀ read 3 _ (period _) short bounded)
