{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenthSquareEta where

-- The two alternatives at S¹² both force the Whitehead product
-- [ι₁₃,η₁₃²] to survive. If a binary class with nonzero Hopf mark
-- dies at S¹³, the Whitehead column at S¹² has a nonzero kernel.
-- Its midpoint then vanishes, and E² is injective on the S¹¹ axis.

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import ThreeByThree using (Period)
open import FourteenthCorrection

private module ThirteenthLiftEta where
  -- The second twelfth-stem generator on S¹², followed by η².
  -- Its Hopf mark is the midpoint of the third stem. The class
  -- itself has exponent two and suspends twice to zero.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
  open import Cubical.Data.Nat using (ℕ; suc; snotz)
  open import Cubical.Homotopy.Group.Base using (π'; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Third using (third-stem-at-one)
  open import StableSecond using (second-stem-at-one)
  open import IndexedSuspension using (same)
  open import LowProducts using (η; η²; η²·η; module η²η)
  open import MuProduct using (module Right)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import ThirteenJames using (c₁₂; high; high-dies)
  open import FourteenTopAxes using (E₁₃)
  import EtaSuspensionMarks as M
  import JamesInvariant
  open ST using (∣_∣₂)

  lift = fst (Right.by-η (S₊∙ 12) 22) c₁₂

  private
    module Law = JamesInvariant.With 9 21 (7 , refl) (6 , refl) {22} (η 19) (6 , refl) (5 , refl)
      using (natural)
    abstract
      three : η²η.at 16 ≡ ∣ η² 17 ∘∙ η 20 ∣₂
      three = cong ∣_∣₂ (cong₂ _∘∙_ (same 22 20 (η²η.left 16) (η² 17) (M.left² 16))
        (same 23 22 (η²η.right 16) (η 20) (M.right² 16)))

      commute : (m n : ℕ) (u : S₊∙ (suc (suc n)) →∙ S₊∙ (suc n))
        (x : π' (suc n) (S₊∙ (suc m))) →
        ST.map (suspMap {A = S₊∙ (suc m)} (suc n)) (ST.map (_∘∙ u) x) ≡
        ST.map (_∘∙ suspMap (suc n) u) (ST.map (suspMap {A = S₊∙ (suc m)} n) x)
      commute m n u = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (suspend-composite-at n (suc n) f u)

  abstract
    period : Period 2 A₁₂ lift
    period = Right.twice (S₊∙ 12) 22 c₁₂

    dies : isInKer E₁₃ (fst E₁₂ lift)
    dies = cong (fst E₁₃) (commute 11 24 (η 22) c₁₂)
      ∙ commute 12 25 (η 23) (fst ThirteenJames.E₁₂ c₁₂)
      ∙ cong (fst (Right.by-η (S₊∙ 14) 24)) high-dies
      ∙ IsGroupHom.pres1 (snd (Right.by-η (S₊∙ 14) 24))

    hopf : fst H₁₂ lift ≡ pos 12 ℤ[ J.Z ]· C.generator
    hopf = Law.natural c₁₂
      ∙ cong (fst (Right.by-η (S₊∙ 21) 20)) (high ∙ second-stem-at-one 17)
      ∙ sym three ∙ η²·η 16 ∙ cong (pos 12 ℤ[ J.Z ]·_) (sym (third-stem-at-one 16))

    detected : ¬ isInKer H₁₂ lift
    detected p = snotz (C.detect 12 (sym hopf ∙ p))

open import Cubical.Foundations.Prelude hiding (lower)
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.Sum as Sum
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Third using (third-stem)
open import FourteenTwelfthColumn
open import FourteenTwelfthSplit using (A₁₁; q)
open import FourteenTopAxes
open import FourteenMiddleProducts using (σ²₁₁; point)
open import FourteenMiddleCharts using (sufficient; read-zero)
open import DyadicPowers using (dyadic; natural)
open import CyclicDyadic using (module Powers)
open import CyclicInvolutionMatch using (module At)
module L = ThirteenthLiftEta using (detected; dies; lift; period)
import SevenBinaryChart as Seven
import TenBinaryChart as Ten
open IsGroupHom

private
  module Match = At 23 (third-stem 18) 12 refl using (unique)

  module V₀ = GroupStr (snd Ten.Q.Y.C)
  e₁ : fst Ten.Q.Y.C
  e₁ = Ten.Q.X.A.one , (0 , tt)
  mid = pos 12 ℤ[ F ]· U.generator

  abstract
    nonzero : ¬ (mid ≡ X.1g)
    nonzero p = snotz (U.detect 12 p)

    two-mid : Period 2 F mid
    two-mid = sym (multiply F U.generator 2 12) ∙ U.period _

    zero-mid : isInKer H₁₂ (fst d mid)
    zero-mid = cong (fst H₁₂) (homPresℤ· d U.generator (pos 12)
      ∙ cong (pos 12 ℤ[ A₁₂ ]·_) mark) ∙ read-zero

    nonzero-double : (v : fst F) → fst d v ≡ L.lift → ¬ Period 2 F v
    nonzero-double v e p = L.detected (cong (fst H₁₂) (sym e ∙ cong (fst d)
      (Match.unique v mid p two-mid (λ z → L.detected
        (cong (fst H₁₂) (sym e ∙ cong (fst d) z ∙ pres1 (snd d)) ∙ pres1 (snd H₁₂))) nonzero))
      ∙ zero-mid)

    lower : isInKer E₁₂ L.lift → Null
    lower t = T.rec (V.is-set _ _) (λ { (v , e) →
      let z = pos 2 ℤ[ F ]· v
          dies = homPresℤ· d v (pos 2) ∙ cong (pos 2 ℤ[ A₁₂ ]·_) e ∙ L.period
      in cong (pos 12 ℤ[ A₁₂ ]·_) (sym mark) ∙ sym (homPresℤ· d U.generator (pos 12))
        ∙ cong (fst d) (Match.unique mid z two-mid (two z dies) nonzero (nonzero-double v e))
        ∙ dies }) (kernel _ t)

    axis : Ten.Q.Mark A₁₁ σ²₁₁ → ¬ (point ≡ 1π' 25)
    axis (a , p) e = snotz (cong (λ y → fst (fst y))
      (sym (retEq (fst a) (dyadic Ten.Q.Y.C 3 e₁)) ∙ cong (invEq (fst a))
        (natural (GroupEquiv→GroupHom a) 3 e₁ ∙ cong (dyadic A₁₁ 3) p
          ∙ sym (Powers.read A₁₁ 3 σ²₁₁) ∙ e ∙ sym (pres1 (snd a)))
        ∙ retEq (fst a) V₀.1g))

abstract
  midpoint : Seven.Live → ¬ (point ≡ 1π' 25)
  midpoint l = T.rec (Cubical.Foundations.HLevels.isPropΠ λ _ → Empty.isProp⊥) axis (Ten.next l)

  upper : Seven.Live → Null → Live
  upper l h p = midpoint l (sufficient h point (homPresℤ· q σ²₁₁ (pos 8) ∙ p))

  live : Seven.Live → ¬ (Q₁₃.w ≡ 1π' 27)
  live l p = T.rec Empty.isProp⊥ (Sum.rec
    (λ t → With.second-live (upper l (lower t)) p)
    (λ t → With.second-live (upper l (lower (t ∙ p))) p))
    (Q₁₃.possible _ L.dies)
