{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.Eleventh where

-- The bracket <sigma_2, 16, nu_2> represented at the first stable
-- sphere for stem 11: S^24 -> S^13.  Membership is not generation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
import HigherStems.HopfPrimary as Hopf
import HigherStems.Toda as Toda

left : S₊∙ 20 →∙ S₊∙ 13
left = Hopf.σ₂ 4

middle : S₊∙ 20 →∙ S₊∙ 20
middle = degree 19 16

-- Keep the right map literally suspended, as required by target-degree.
right : S₊∙ 23 →∙ S₊∙ 20
right = suspMap 21 (Hopf.ν₂ 14)

module Bracket = Toda.Bracket left middle right

representative : Bracket.LeftNull → Bracket.RightNull → Stem.Representative 11 0
representative = Bracket.representative

Candidate : Type₀
Candidate = Bracket.Candidate

module WithPeriods
  (third-period : pos 24 ℤ[ Hopf.Three.G 0 ]· ST.∣ Hopf.ν 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Three.G 0)))
  (seventh-period : pos 240 ℤ[ Hopf.Seven.G 0 ]· ST.∣ Hopf.σ 0 ∣₂
    ≡ GroupStr.1g (snd (Hopf.Seven.G 0))) where
  private module P = Hopf.WithPeriods third-period seventh-period

  abstract
    left-zero : ST.∣ left ∘∙ middle ∣₂ ≡ ST.∣ const∙ (S₊∙ 20) (S₊∙ 13) ∣₂
    left-zero = source-degree 19 16 left ∙ P.sixteen-σ₂ 4

    right-zero : ST.∣ middle ∘∙ right ∣₂ ≡ ST.∣ const∙ (S₊∙ 23) (S₊∙ 20) ∣₂
    right-zero = target-degree (Hopf.ν₂ 14) 16
      ∙ sym (homPresℤ· (suspMapπ'Hom 21) ST.∣ Hopf.ν₂ 14 ∣₂ (pos 16))
      ∙ cong (fst (suspMapπ'Hom 21)) (P.sixteen-ν₂ 14)
      ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom 21))

    exists : PT.∥ Candidate ∥₁
    exists = Bracket.from-null-classes left-zero right-zero
