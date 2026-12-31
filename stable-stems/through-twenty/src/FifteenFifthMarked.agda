{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenFifthMarked where

-- The two indeterminacies of ⟨u,2,8σ₂⟩ in π₂₀(S⁵) vanish.
-- The suspended involution Eu is twice a class on S⁶, and E
-- is injective on the output. Thus the bracket itself, together
-- with the suspended binary class from S³, specifies both axes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import ThreeByThree using (send; Period)

private module TodaDivisibility where
  -- For ⟨a,g,h⟩, divisibility of h kills the left indeterminacy.
  -- Divisibility of Ea suffices for the right indeterminacy if E
  -- is injective on the output. The two exponents need not agree.
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Susp.Base using (Susp∙)
  open import Cubical.Algebra.Group.Morphisms using (isInjective)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import StemSeven.EtaPre as Pre
  open S using (∣_∣₂)

  module At (D : Pointed₀) (m n : ℕ) where
    C = S₊∙ (suc n)
    E = suspMapπ'Hom {A = D} (suc m)
    P = π'Gr (suc n) D
    Q = π'Gr (suc m) C

    abstract
      left : (p : ℕ) (h : S₊∙ (suc m) →∙ C)
        (b : S₊∙ (suc m) →∙ C) → pos p ℤ[ π'Gr m C ]· ∣ b ∣₂ ≡ ∣ h ∣₂ →
        ((x : fst P) → Period p P x) →
        (x : fst P) → fst (Pre.With.At.by h D) x ≡ 1π' _
      left p h b r exponent = S.elim (λ _ → S.isSetPathImplicit) λ u →
        let e = suspMapπ'Hom {A = C} m
            f = π'∘∙Hom (suc m) u
        in cong (fst f) (cong (fst e) (sym r) ∙ homPresℤ· e ∣ b ∣₂ (pos p))
          ∙ homPresℤ· f ∣ suspMap m b ∣₂ (pos p)
          ∙ send {n = p} (Pre.With.At.by b D) ∣ u ∣₂ (exponent ∣ u ∣₂)

      right : (p : ℕ) (a : fst (π'Gr n D))
        (b : fst (π'Gr (suc n) (Susp∙ (typ D)))) →
        pos p ℤ[ π'Gr (suc n) (Susp∙ (typ D)) ]· b ≡ fst (suspMapπ'Hom n) a →
        ((v : fst Q) → Period p Q v) → isInjective E →
        (f : C →∙ D) → ∣ f ∣₂ ≡ a → (v : fst Q) → fst (π'∘∙Hom (suc m) f) v ≡ 1π' _
      right p a b r exponent mono f t = S.elim (λ _ → S.isSetPathImplicit) λ v →
        let e = suspMapπ'Hom {A = D} n
            g = Pre.With.At.by v (Susp∙ (typ D))
        in mono ∣ f ∘∙ v ∣₂
          (cong ∣_∣₂ (suspend-composite-at n (suc m) f v)
          ∙ cong (fst g) (cong (fst e) t ∙ sym r) ∙ homPresℤ· g b (pos p) ∙ killed v b)
        where
        killed : (v : S₊∙ (suc (suc m)) →∙ C) (y : fst (π'Gr (suc n) (Susp∙ (typ D)))) →
          Period p (π'Gr (suc (suc m)) (Susp∙ (typ D))) (fst (Pre.With.At.by v (Susp∙ (typ D))) y)
        killed v = S.elim (λ _ → S.isSetPathImplicit) λ u →
          send {n = p} (π'∘∙Hom (suc (suc m)) u) ∣ suspMap (suc m) v ∣₂
            (send {n = p} (suspMapπ'Hom {A = C} (suc m)) ∣ v ∣₂ (exponent ∣ v ∣₂))

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; idGroupHom; idGroupEquiv; compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.HopfPrimary using (σ₂)
open import HigherStems.ScalarComposition using (pinchMultiple-class)
open import UnstableClient using (thirteen-six)
open import LowClassification using (thirteen-five)
open import EighthClassification using (eighth-stem)
open import FifteenFifthInclusion using (A₅; a; H)
open import FifteenFifthMono using (injective)
open import FifteenFifthBracket using (Witness; exists; Mark)
open import FifteenFifthBinary using (module Primary; module At)
open import ChosenCharts using (C)
open import KleinKernel using (Klein)
open import FiveDouble using (division)
import FifteenFifthExponent as F
import FifteenFifthIntegral as I
import FifteenThirdFiveMark as Five
import FifteenCubicMark as Three
import FifthInvolution as U
open import FiveFibre using (James; Agreement)
import FifteenFifthHopf as Hopf
import FiveJames
import NinthStemCandidate as N

import TodaClassReading
import KleinMarked
open S using (∣_∣₂)

private
  module V = TodaDivisibility.At (S₊∙ 5) 18 11 using (P; Q; left; right)
  module L = Chart 59 U.B thirteen-six using (divide)
  e = suspMapπ'Hom {A = S₊∙ 11} 17
  b = suspMap 17 (σ₂ 2)

  abstract
    right : pos 8 ℤ[ π'Gr 18 (S₊∙ 12) ]· ∣ b ∣₂ ≡ ∣ N.right ∣₂
    right = sym (homPresℤ· e ∣ σ₂ 2 ∣₂ (pos 8)) ∙ cong (fst e) (pinchMultiple-class 17 8 (σ₂ 2))

    eight : (x : fst V.P) → Period 8 V.P x
    eight x = multiply V.P x 4 2 ∙ cong (pos 4 ℤ[ V.P ]·_) (Chart.period 1 _ thirteen-five x)
      ∙ rUnitℤ· V.P (pos 4)

    two : (x : fst V.Q) → Period 2 V.Q x
    two x = let d = eighth-stem 2 in
      subst (Period 2 V.Q) (secEq (fst d) x)
        (send {n = 2} (GroupEquiv→GroupHom d) _ (plane (invEq (fst d) x)))
      where
      plane : (v : fst Klein) → Period 2 Klein v
      plane (i , j) = ≡-× (bit i) (bit j)
        where
        bit : (i : fst (C 2)) → Period 2 (C 2) i
        bit = Chart.period 1 _ idGroupEquiv

    half : Σ[ x ∈ fst U.B ] pos 2 ℤ[ U.B ]· x ≡ fst U.E U.u
    half = L.divide 29 2 refl (fst U.E U.u) (multiply U.B (fst U.E U.u) 15 2
      ∙ cong (pos 15 ℤ[ U.B ]·_) (send {n = 2} U.E U.u U.order) ∙ rUnitℤ· U.B _)

  module R = TodaClassReading.At {m = 18} {n = 11} {C = S₊∙ 12} {D = S₊∙ 5} {W = A₅}
    U.u N.middle N.right idGroupHom
    (V.left 8 N.right b right eight) (V.right 2 U.u (fst half) (snd half) two injective)
    using (Witness; computes; value)

  read : Witness → R.Witness
  read (x , _ , ((g , p) , m) , _) = g , p , x , m

  choices : T.∥ R.Witness ∥₁
  choices = T.map read exists

y : fst A₅
y = R.value choices

abstract
  unique : (x : fst A₅) → Mark x → y ≡ x
  unique x ((g , p) , m) = R.computes choices g p x m

  marked : T.∥ Mark y ∥₁
  marked = T.map (λ w → subst Mark (sym (unique (fst w) (At.marked w))) (At.marked w)) exists

  hopf : (h : James) → Agreement h → fst (H h) y ≡ Hopf.q
  hopf h p = T.rec (S.squash₂ _ _) (λ w → cong (fst (H h)) (unique (fst w) (At.marked w))
    ∙ At.Read.hopf w h p) exists

private
  module K = KleinMarked.Mark {D = A₅} {Y = Primary.group} fst (kerGroup≡ Primary.scale) a y
    using (Pair; unique)
  abstract
    chosen : K.Pair
    chosen = T.rec2 K.unique (λ w t →
      let module B = At.Read w (fst t) (snd t) in
        B.chart , B.first , B.second ∙ sym (unique (fst w) (At.marked w)))
      exists FiveJames.extension

binary : GroupEquiv Klein Primary.group
binary = fst chosen

fifth : GroupEquiv (C 5) F.Primary.group
fifth = compGroupEquiv Five.chart (F.At.P.equivalence division)

module Whole = I.Mark division binary Three.five fifth

twenty-five : GroupEquiv I.P A₅
twenty-five = Whole.chart

abstract
  first : fst (fst twenty-five) ((fone , fzero) , fzero , fzero) ≡ a
  first = Whole.first (fone , fzero) ∙ fst (snd chosen)

  second : fst (fst twenty-five) ((fzero , fone) , fzero , fzero) ≡ y
  second = Whole.first (fzero , fone) ∙ snd (snd chosen)
