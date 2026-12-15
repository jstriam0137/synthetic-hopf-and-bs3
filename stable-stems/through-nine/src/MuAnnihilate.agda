{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuAnnihilate where

-- Every map from Σ³K to S³ is either null or factors through S⁷.
-- Consequently every composite S¹² → Σ³K → S³ is null.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemSeven.JamesEta using (η₇)
open import UnstableClient using (fifth-stem)
open import UnstableEta using (a₇; cases-eight)
open import LowMooreAdjoint using (s)
open import MuRestriction using (M; K; bottom; unique; onto)

private
  module At (f : M →∙ S₊∙ 3) (z : S₊∙ 12 →∙ M) where
    abstract
      through : (a : π' 7 (S₊∙ 3)) →
        ∣ f ∘∙ bottom ∣₂ ≡ ST.map (_∘∙ η₇) a → ∣ f ∘∙ z ∣₂ ≡ 1π' 12
      through = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
        λ u e → T.rec (ST.squash₂ _ _) (λ { (v , t) →
          let p = unique f (u ∘∙ v) (e ∙ cong (ST.map (u ∘∙_)) (sym t)
                    ∙ cong ∣_∣₂ (sym (∘∙-assoc u v bottom))) in
          cong (ST.map (_∘∙ z)) p ∙ cong ∣_∣₂ (∘∙-assoc u v z)
            ∙ cong (fst (π'∘∙Hom 11 u)) (isContr→isProp (fifth-stem 0) ∣ v ∘∙ z ∣₂ (1π' 12))
            ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 11 u)) }) (onto η₇)

      trivial : ∣ f ∘∙ bottom ∣₂ ≡ 1π' 8 → ∣ f ∘∙ z ∣₂ ≡ 1π' 12
      trivial p = cong (ST.map (_∘∙ z)) (unique f (const∙ _ _)
        (p ∙ sym (cong ∣_∣₂ (constantPointed≡ _ refl))))
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

abstract
  zero : (f : M →∙ S₊∙ 3) (z : S₊∙ 12 →∙ M) → ∣ f ∘∙ z ∣₂ ≡ 1π' 12
  zero f z = T.rec (ST.squash₂ _ _) (λ { (inl p) → At.trivial f z p
                                       ; (inr p) → At.through f z a₇ p })
    (cases-eight ∣ f ∘∙ bottom ∣₂)

  kill : (f : M →∙ S₊∙ 3) (v : S₊∙ 9 →∙ K) → ∣ f ∘∙ s (s (s v)) ∣₂ ≡ 1π' 12
  kill f v = zero f (s (s (s v)))
