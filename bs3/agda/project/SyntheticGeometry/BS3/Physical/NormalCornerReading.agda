{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.NormalCornerReading where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Physical.HexagonSectorCriterion as C

module Corner (I : Type) (L : I → Type) (i : I) (decide : Discrete I)
  (normal-bit : S.Incidence.Vertex I L → Bool) where
  module Color = C.Coordinates I L i decide normal-bit using (corner-color)
  at-axis : (u : (j : S.OtherAxis I i) → L (fst j))
    → Color.corner-color (i , u) ≡ inl (normal-bit (inr (inl (i , u))))
  at-axis u with decide i i
  ... | yes _ = refl
  ... | no n = Empty.rec (n refl)

module _ {ℓ ℓ′ : Level} {A : Type ℓ} {X : Type ℓ′} where
  abstract
    append : (f : A → X) {x : X} {a b c : A}
      (p : x ≡ f a) (q : a ≡ b) (r : b ≡ c) (s : x ≡ f b)
      → p ∙ cong f q ≡ s → p ∙ cong f (q ∙ r) ≡ s ∙ cong f r
    append f p q r s h = cong (p ∙_) (cong-∙ f q r)
      ∙ assoc p (cong f q) (cong f r) ∙ cong (_∙ cong f r) h
