{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaTriple where

-- The unstable third multiple. After E₅ we can apply the shuffle
-- with degree three to any defining systems. The two minus signs
-- from suspension and shuffling cancel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspendedClasses using (normalize)
open import HigherStems.HopfPrimary using (module Three)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; E₅; E₆)
open import BetaOne as B using (α₁)
import HopfKernel.Brunerie as Whitehead
import FifthInjection
import BetaFive as Five
import BetaSeven as Seven
import HigherStems.Toda as Toda
import TodaSuspension as Suspension
import TodaDegreeShuffle

module Six = Toda.Bracket (α₁ 1) (α₁ 4) (α₁ 7)
module Shift = TodaDegreeShuffle.For (α₁ 1) (α₁ 4) (α₁ 7) 3
open Shift public using (Member; Candidate)
post = π'∘∙Hom 15 (α₁ 1)

private
  module U = GroupStr (snd (A 5))
  module V = GroupStr (snd (A 6))
  module S = Suspension.Between (α₁ 0) (α₁ 3) (α₁ 6)
  module W = Whitehead.Critical 6
  module Apply = Shift.With (isConnectedSubtr 3 4 (sphereConnected 6))
    W.suspension-onto (B.three 1) (B.three 7)
  open IsGroupHom

  abstract
    step : (k : ℕ) → ∣ suspFun∙ (fst (α₁ k)) ∣₂ ≡ ∣ α₁ (suc k) ∣₂
    step k = cong ∣_∣₂ (normalize (Three.index k) (α₁ k)) ∙ B.step k

    suspend : (x : fst (A 5)) → Five.Member x → Six.Member (V.inv (fst E₅ x))
    suspend = S.member-at (α₁ 1) (α₁ 4) (α₁ 7) (step 0) (step 3) (step 6)

abstract
  exists : T.∥ Candidate ∥₁
  exists = Shift.exists (B.three 7) (T.map (λ { (x , p) → _ , suspend x p }) Five.exists)

  shuffle : (x : fst (A 5)) → Five.Member x → (c : Candidate) →
    fst E₅ (pos 3 ℤ[ A 5 ]· x) ≡ fst post (fst c)
  shuffle x p (y , q) = homPresℤ· E₅ x (pos 3)
    ∙ sym (GroupTheory.invInv (A 6) _)
    ∙ cong V.inv (sym (presinv (snd scale) (fst E₅ x))
      ∙ sym (Apply.shuffle _ (suspend x p) y q))
    ∙ GroupTheory.invInv (A 6) _
    where
    open import StemSeven.TorsionTransfer using (module Torsion)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    scale : GroupHom (A 6) (A 6)
    scale = Torsion.scale (A 6) (π'-comm 14 {A = S₊∙ 6}) 3

  post-three : (y : fst (π'Gr 15 (S₊∙ 9))) → pos 3 ℤ[ A 6 ]· fst post y ≡ V.1g
  post-three = Shift.K.left-period W.suspension-onto 3 (B.three 1)

  nine : (x : fst (A 5)) → Five.Member x → pos 9 ℤ[ A 5 ]· x ≡ U.1g
  nine x p = FifthInjection.injective _ (T.rec (V.is-set _ _) (λ c →
    cong (fst E₅) (multiply (A 5) x 3 3) ∙ homPresℤ· E₅ _ (pos 3)
    ∙ cong (pos 3 ℤ[ A 6 ]·_) (shuffle x p c) ∙ post-three (fst c)) exists)

  independent : (c d : Five.Candidate) → pos 3 ℤ[ A 5 ]· fst c ≡ pos 3 ℤ[ A 5 ]· fst d
  independent (x , p) (y , q) = T.rec (U.is-set _ _) (λ c →
    isInjective→isMono E₅ FifthInjection.injective (shuffle x p c ∙ sym (shuffle y q c))) exists

  kernel : (c : Candidate) → isInKer E₆ (fst post (fst c))
  kernel c = T.rec (GroupStr.is-set (snd (A 7)) _ _) (λ { (x , p) →
    cong (fst E₆) (sym (shuffle x p c)) ∙ homPresℤ· to-seven x (pos 3)
      ∙ cong (pos 3 ℤ[ A 7 ]·_) (Five.image x p) ∙ Seven.three }) Five.exists

  criterion : (x : fst (A 5)) → Five.Member x → (c : Candidate) →
    (pos 3 ℤ[ A 5 ]· x ≡ U.1g) ≡ isInKer post (fst c)
  criterion x p c = hPropExt (U.is-set _ _) (V.is-set _ _)
    (λ q → sym (shuffle x p c) ∙ cong (fst E₅) q ∙ pres1 (snd E₅))
    (λ q → FifthInjection.injective _ (shuffle x p c ∙ q))

  detects : ((z : fst (A 6)) → isInKer E₆ z → pos 3 ℤ[ A 6 ]· z ≡ V.1g) →
    (c : Candidate) → ¬ isInKer post (fst c) → ¬ (Seven.β₁ ≡ 1π' 17)
  detects exponent c nz vanish = nz (T.rec (V.is-set _ _) (λ { (x , p) →
    sym (shuffle x p c) ∙ homPresℤ· E₅ x (pos 3)
      ∙ exponent (fst E₅ x) (Five.image x p ∙ vanish) }) Five.exists)
