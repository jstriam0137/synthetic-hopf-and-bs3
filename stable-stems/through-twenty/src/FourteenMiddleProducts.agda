{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenMiddleProducts where

-- Compare the two upper Whitehead tests on the same sphere S¹¹.
-- Here c₁₁ is obtained by composing the twelfth-stem generator with η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Nat
import Cubical.Data.Empty
import Cubical.Relation.Nullary
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.TwoValues using (module Pair)
open import StableSecond using (second-stem; second-stem-at-one)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (η; ν; η²·η; η²; module η²η)
open import IndexedSuspension using (same)
open import MuProduct using (module Right)
open import ThirteenJames using (c₁₁)
open import ThirteenColumns using (low-column)
open import FourteenthCorrection
open import FourteenTwelfthColumn
open import FourteenTwelfthSplit
open import FourteenTopAxes
import FourteenthOctonion as Oct
import StemSeven.TorsionTransfer as TT
import EtaSuspensionMarks as M
open IsGroupHom
open S using (∣_∣₂)

cη : fst A₁₁
cη = fst (Right.by-η (S₊∙ 11) 21) c₁₁

private
  abstract
    three : η²η.at 18 ≡ ∣ η² 19 ∘∙ η 22 ∣₂
    three = cong ∣_∣₂ (cong₂ _∘∙_ (same 24 22 (η²η.left 18) (η² 19) (M.left² 18))
      (same 25 24 (η²η.right 18) (η 22) (M.right² 18)))

    commute : (x : π' 24 (S₊∙ 11)) →
      fst E₁₁ (fst (Right.by-η (S₊∙ 11) 21) x) ≡
      fst (Right.by-η (S₊∙ 12) 22) (S.map (suspMap {A = S₊∙ 11} 23) x)
    commute = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong ∣_∣₂ (suspend-composite-at 23 24 g (η 21))

abstract
  comparison : fst E₁₁ cη ≡ pos 12 ℤ[ A₁₂ ]· wν
  comparison = commute c₁₁
    ∙ cong (fst (Right.by-η (S₊∙ 12) 22))
      (sym low-column ∙ cong (fst ThirteenColumns.D₁₂.attaching) (second-stem-at-one 19))
    ∙ cong ∣_∣₂ (∘∙-assoc ThirteenColumns.W₁₂.W.w (η² 19) (η 22))
    ∙ cong (fst d) (sym three ∙ η²·η 18) ∙ homPresℤ· d ∣ ν 18 ∣₂ (pos 12)

  down : Null → cη ≡ 1π' 25
  down h = eleven-inj _ (comparison ∙ h)

  up : cη ≡ 1π' 25 → Null
  up h = sym comparison ∙ cong (fst E₁₁) h ∙ pres1 (snd E₁₁)

  killed-cη : isInKer q cη
  killed-cη = cong (fst E₁₂) comparison ∙ homPresℤ· E₁₂ wν (pos 12)
    ∙ cong (pos 12 ℤ[ A₁₃ ]·_) killed ∙ rUnitℤ· A₁₃ (pos 12)

  spans : (x : fst A₁₁) → isInKer q x →
    T.∥ Σ[ n ∈ Cubical.Data.Nat.ℕ ] pos n ℤ[ A₁₁ ]· cη ≡ x ∥₁
  spans x p = T.map (λ { (v , t) →
    let n , b = powers v
    in n , isInjective→isMono E₁₁ eleven-inj
      (homPresℤ· E₁₁ cη (pos n)
      ∙ cong (pos n ℤ[ A₁₂ ]·_) comparison
      ∙ sym (homPresℤ· (Split.L.scale 12) wν (pos n))
      ∙ cong (pos 12 ℤ[ A₁₂ ]·_) b ∙ t) }) (residual _ p (J.suspends x))

private module Axis = Pair A₁₁ cη (Right.twice (S₊∙ 11) 21 c₁₁)

σ²₁₀ = fst (iterate 21 7 2) σ²₈
σ²₁₁ = fst E₁₀ σ²₁₀
σ²₁₂ = fst E₁₁ σ²₁₁
point = pos 8 ℤ[ A₁₁ ]· σ²₁₁

abstract
  candidates : (x : fst A₁₁) → isInKer q x → T.∥ Axis.Either x ∥₁
  candidates x p = T.map (λ { (n , t) → subst Axis.Either t (Axis.times n) }) (spans x p)

  alternatives : Live → Cubical.Relation.Nullary.¬ Axis.Either point
  alternatives live t = live (sym (homPresℤ· q σ²₁₁ (pos 8))
    ∙ Sum.rec (λ z → cong (fst q) z ∙ pres1 (snd q)) (λ z → cong (fst q) z ∙ killed-cη) t)

  survive : Cubical.Relation.Nullary.¬ Axis.Either point → Live
  survive h p = T.rec Cubical.Data.Empty.isProp⊥ h (candidates point
    (homPresℤ· q σ²₁₁ (pos 8) ∙ p))

  period₁₂ : Period 16 A₁₂ σ²₁₂
  period₁₂ = sym (snd (TT.two 7) A₁₂ a fifteen)
    ∙ cong (pos 8 ℤ[ A₁₂ ]·_) binary ∙ rUnitℤ· A₁₂ (pos 8)
    where
    a : fst A₁₂
    a = pos 16 ℤ[ A₁₂ ]· σ²₁₂
    binary : Period 2 A₁₂ a
    binary = intersection _ (homPresℤ· E₁₂ σ²₁₂ (pos 16) ∙ sixteen)
      (homPresℤ· H₁₂ σ²₁₂ (pos 16)
        ∙ cong (pos 16 ℤ[ J.Z ]·_) (J.suspends σ²₁₁) ∙ rUnitℤ· J.Z (pos 16))
    hom : GroupHom Oct.upper A₁₂
    hom = compGroupHom Oct.post (iterate 21 7 4)
    at-square : fst hom Oct.C.generator ≡ σ²₁₂
    at-square = refl
    fifteen : Period 15 A₁₂ a
    fifteen = sym (multiply A₁₂ σ²₁₂ 15 16)
      ∙ subst (Period 240 A₁₂) at-square
        (send {n = 240} hom Oct.C.generator (Oct.C.period Oct.C.generator))

  period₁₁ : Period 16 A₁₁ σ²₁₁
  period₁₁ = eleven-inj _ (homPresℤ· E₁₁ σ²₁₁ (pos 16) ∙ period₁₂)

  period₁₀ : Period 16 A₁₀ σ²₁₀
  period₁₀ = ten-inj _ (homPresℤ· E₁₀ σ²₁₀ (pos 16) ∙ period₁₁)
