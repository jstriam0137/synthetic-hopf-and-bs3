{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyEightNine where

-- In the exact sequence for E₈ the boundary source is ternary and
-- the James target vanishes. Together with the octonionic splitting
-- this identifies every binary layer on S⁷, S⁸ and S⁹.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import OddSphereFiniteness using (module Odd)
open import EightLetterComparison using (James; Agreement; extension)
open import TwentySevenEight public using (A₇; A₈; c₇; c₈; E₇)
open import TwentySevenEight using (finite; cancel; power)
import TwentySevenEight as Seven
import EighteenEightBound as Old
import ThirteenComplete
import TwelfthStable
import BinaryEHPKernel
import BinaryJamesRange
import LoopCancellation
import DyadicRestriction
open IsGroupHom

A₉ = π'Gr 28 (S₊∙ 9)
c₉ = π'-comm 27 {A = S₊∙ 9}
E₈ = suspMapπ'Hom {A = S₊∙ 8} 27

module On (h : James) (a : Agreement h) where
  open Old.On h a using (module J; module F)
  c = isConnectedSubtr 4 19 F.C.stage-connectivity
  high = BinaryJamesRange.below J.G.fib 28 1 F.high
  private module N = BinaryJamesRange.At (S₊∙ 8) (S₊∙ 16) h J.j (λ _ → refl) 25 c high
  module Q = BinaryEHPKernel.At.On (S₊∙ 8) (S₊∙ 16) h J.j (λ _ → refl) 26
  module Z = Chart 2 (π'Gr 29 (S₊∙ 17)) (ThirteenComplete.stable 2)
  module R = Q.With (LoopCancellation.For.cancel J.G.fib c 25 high) 0 1 Z.period
  W = π'Gr 27 J.F.fib

  abstract
    mono : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInKer E₈ x → x ≡ 1π' 28
    mono r x t z = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      cong fst (N.Count.monic finite r {x = x , t} {y = 1π' 28 , pres1 (snd N₀.scale)}
        (cancel {W} r (fst N.i x) (subst (Period 3 W) e (send {n = 3} N.d v (Z.period v)))
          (send {n = 2 ^ r} N.i x t) ∙ sym (pres1 (snd N.i)))) }) (N.previous x z)
      where module N₀ = Torsion A₈ c₈ (2 ^ r)

    hit : (r : ℕ) (x : fst A₉) → Period (2 ^ r) A₉ x → isInIm E₈ x
    hit r x t = R.descend r (power r) x (isContr→isProp (TwelfthStable.stable 3) _ _)
      T.∣ 1π' 28 , pres1 (snd E₈) ∙ sym t ∣₁

abstract
  mono : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInKer E₈ x → x ≡ 1π' 28
  mono r x t z = T.rec (ST.squash₂ _ _) (λ { (h , a) → On.mono h a r x t z }) extension

  hit : (r : ℕ) (x : fst A₉) → Period (2 ^ r) A₉ x → isInIm E₈ x
  hit r x t = T.rec T.squash₁ (λ { (h , a) → On.hit h a r x t }) extension

module FromSeven = DyadicRestriction.At c₇ c₈ E₇ (λ _ x _ → Seven.mono x)
module FromEight = DyadicRestriction.At c₈ c₉ E₈ mono
module Low = FromSeven.With (Odd.bounded 2 19) Seven.hit
module High = FromEight.With finite hit
pair : (r : ℕ) → GroupEquiv (FromSeven.A.group r) (FromEight.B.group r)
pair r = compGroupEquiv (Low.step r) (High.step r)
