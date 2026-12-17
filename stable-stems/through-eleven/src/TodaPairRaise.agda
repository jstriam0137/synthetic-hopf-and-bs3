{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaPairRaise where

-- Two suspensions retain the sign of a Toda bracket. Each intermediate
-- arrow can be replaced by any representative of its suspended class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (S; iterate)
import HigherStems.Toda as Toda
import TodaSuspension as Suspension

module Twice {a b c d : ℕ} (f : S c →∙ S d) (g : S b →∙ S c) (h : S a →∙ S b)
  (f' : S (suc c) →∙ S (suc d)) (g' : S (suc b) →∙ S (suc c)) (h' : S (suc a) →∙ S (suc b))
  (F : S (suc (suc c)) →∙ S (suc (suc d)))
  (G : S (suc (suc b)) →∙ S (suc (suc c)))
  (H : S (suc (suc a)) →∙ S (suc (suc b))) where
  private
    module A = Suspension.Between f g h
    module B = Suspension.Between f' g' h'
    module Target = Toda.Bracket F G H
    top = π'Gr (suc (suc (suc a))) (S (suc (suc d)))
    E = suspMapπ'Hom {A = S (suc d)} (suc (suc a))
    module V = GroupStr (snd top)

  abstract
    send : ∣ suspFun∙ (fst f) ∣₂ ≡ ∣ f' ∣₂ →
      ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ g' ∣₂ → ∣ suspFun∙ (fst h) ∣₂ ≡ ∣ h' ∣₂ →
      ∣ suspFun∙ (fst f') ∣₂ ≡ ∣ F ∣₂ → ∣ suspFun∙ (fst g') ∣₂ ≡ ∣ G ∣₂ →
      ∣ suspFun∙ (fst h') ∣₂ ≡ ∣ H ∣₂ →
      (x : fst (π'Gr (suc a) (S d))) → Toda.Bracket.Member f g h x →
      Target.Member (fst (iterate (suc a) d 2) x)
    send p q r s t u x h₀ = subst Target.Member
      (cong V.inv (IsGroupHom.presinv (snd E) _) ∙ GroupTheory.invInv top _)
      (B.member-at F G H s t u _ (A.member-at f' g' h' p q r x h₀))
