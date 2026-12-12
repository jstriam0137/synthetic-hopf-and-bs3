{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableSixMono where

-- The missed generator of π₁₄(S⁷) kills the lower James rim.
-- In particular [ι₆,ι₆]η₁₁ vanishes. Precomposition by η₁₂
-- then kills the only remaining column on the seventh stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemThree.FiniteFamilyBound using (ImageBound)
import StemSeven.JamesBound as B
import StemSeven.JamesDescent as J
import StemSeven.LastColumn as L
import StemSeven.LowerRims as R
import StemSeven.SquareTests as H
import UnstableRim as Rim

module Six (e : GroupEquiv (ℤGroup/ 120) (π'Gr 13 (S₊∙ 7)))
  (size : ImageBound 60 (fst B.Six.suspension)) where
  private module W = L.W
  open L using (η)

  abstract
    twelve-mono : isInjective R.D.E
    twelve-mono = Rim.Step.injective 4 11 60 118 (58 , refl) (4 , refl) (3 , refl) B.twelve-eleven e size

    whitehead-eta : ST.∣ W.w ∘∙ η 8 ∣₂ ≡ 1π' 12
    whitehead-eta = twelve-mono ST.∣ W.w ∘∙ η 8 ∣₂
      (cong ST.∣_∣₂ (suspend-composite-at 10 11 W.w (η 8))
        ∙ cong (ST.map (_∘∙ η 9)) W.square-suspends-to-zero
        ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))))

    whitehead-eta-square : L.Test
    whitehead-eta-square = cong ST.∣_∣₂ (sym (∘∙-assoc W.w (η 8) (η 9)))
      ∙ cong (ST.map (_∘∙ η 9)) whitehead-eta
      ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

    thirteen-mono : isInjective B.Six.suspension
    thirteen-mono = L.fourth-injective whitehead-eta-square

  private
    bij : H.Six → BijectionIso (π'Gr 11 (S₊∙ 6)) (π'Gr 12 (S₊∙ 7))
    BijectionIso.fun (bij t) = R.D.E
    BijectionIso.inj (bij t) = twelve-mono
    BijectionIso.surj (bij t) = H.onto-D t

  twelve : H.Six → GroupEquiv (π'Gr 11 (S₊∙ 6)) (π'Gr 12 (S₊∙ 7))
  twelve t = BijectionIsoToGroupEquiv (bij t)

module Five (mono : isInjective B.Six.suspension)
  (size : ImageBound 30 (fst J.double))
  (e : GroupEquiv (ℤGroup/ 60) (π'Gr 12 (S₊∙ 6))) where
  private
    abstract
      single : ImageBound 30 (fst B.Five.suspension)
      single n f = T.map (λ { (l , r) → l , λ i j p →
        isInjective→isMono B.Six.suspension mono (r i j p) }) (size n f)

    bij : H.Five → BijectionIso (π'Gr 10 (S₊∙ 5)) (π'Gr 11 (S₊∙ 6))
    BijectionIso.fun (bij t) = R.C.E
    BijectionIso.inj (bij t) = Rim.Step.injective 3 10 30 58 (28 , refl)
      (2 , refl) (1 , refl) B.eleven-nine e single
    BijectionIso.surj (bij t) = H.onto-C t

  eleven : H.Five → GroupEquiv (π'Gr 10 (S₊∙ 5)) (π'Gr 11 (S₊∙ 6))
  eleven t = BijectionIsoToGroupEquiv (bij t)
