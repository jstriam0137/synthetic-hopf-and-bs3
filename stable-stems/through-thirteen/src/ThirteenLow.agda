{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenLow where

-- The two Hopf fibrations transport the marked classification to
-- the bottom of the thirteenth and fourteenth diagonals.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; GroupEquivDirProd; BijectionIsoToGroupEquiv)
open import HopfLiftDesuspension using (lift-over-sphere)
open import UnstableClient using (quaternionic)
open import ChosenCharts using (C; _⊕_; K; module All)
open import RimProjection using (complete)
open import ThirteenThirdChart public using (P; sixteen-three; first; second)
import TwelfthBottom
import HopfFaithful

module Hopf (n : ℕ) where
  post = π'∘∙Hom (suc (suc n)) HopfMap
  private
    abstract
      onto : isSurjective post
      onto = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
        let (u , e) = lift-over-sphere n f in T.∣ S.∣ u ∣₂ , cong S.∣_∣₂ e ∣₁

  chart : GroupEquiv (π'Gr (suc (suc n)) (S₊∙ 3)) (π'Gr (suc (suc n)) (S₊∙ 2))
  chart = BijectionIsoToGroupEquiv (bijIso post (HopfFaithful.At.injective (suc n)) onto)

fifteen-two : GroupEquiv K (π'Gr 14 (S₊∙ 2))
fifteen-two = compGroupEquiv (TwelfthBottom.With.fifteen-three complete) (Hopf.chart 12)

sixteen-two : GroupEquiv P (π'Gr 15 (S₊∙ 2))
sixteen-two = compGroupEquiv sixteen-three (Hopf.chart 13)

seventeen-four : GroupEquiv ((C 8 ⊕ C 2 ⊕ C 3) ⊕ P) (π'Gr 16 (S₊∙ 4))
seventeen-four = compGroupEquiv
  (GroupEquivDirProd (All.seventeen-seven complete) sixteen-three) (quaternionic 15)
