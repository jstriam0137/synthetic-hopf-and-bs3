{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.VertexAntipode where

-- The opposite vertex is the vertex action of the actual signed-family
-- transport.  Its rank is unchanged, so no flag edge joins it to itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (neq₀₁; neq₀₂; neq₁₂; neq₁₀; neq₂₀; neq₂₁)
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.VertexLinks as K

private
  left-injective : {X Y : Type} {x y : X} → Path (X ⊎ Y) (inl x) (inl y) → x ≡ y
  left-injective p = lower (Sum.⊎Path.encode _ _ p)
  right-injective : {X Y : Type} {x y : Y} → Path (X ⊎ Y) (inr x) (inr y) → x ≡ y
  right-injective p = lower (Sum.⊎Path.encode _ _ p)
  same-index : {I : Type} (set-I : isSet I) (L : I → Type) (i : I) (x y : L i)
    → Path (Σ I L) (i , x) (i , y) → x ≡ y
  same-index set-I L i x y p = subst (λ q → PathP (λ j → L (q j)) x y)
    (set-I i i (cong fst p) refl) (λ j → p j .snd)

module Signed (I : Type) (L : I → Type) (signs : (i : I) → PT.∥ L i ≃ Bool ∥₁) where
  module Antipode = A.Signed I L signs using (flip-vertex; antipode-vertex; module Flip)
  open S.Incidence I L using (Vertex)
  open F.Signed I L using (Edges; presentation)
  opposite = Antipode.flip-vertex

  rank : Vertex → S.Axis
  rank (inl _) = S.x₀
  rank (inr (inl _)) = S.x₁
  rank (inr (inr _)) = S.x₂
  rank-opposite : (v : Vertex) → rank (opposite v) ≡ rank v
  rank-opposite (inl _) = refl
  rank-opposite (inr (inl _)) = refl
  rank-opposite (inr (inr _)) = refl

  opposite-distinct : isSet I → PT.∥ I ∥₁ → ((i : I) → PT.∥ S.OtherAxis I i ∥₁)
    → (v : Vertex) → ¬ (opposite v ≡ v)
  opposite-distinct set-I inhabited others (inl (i , x)) p = Antipode.Flip.different i x
    (sym (same-index set-I L i _ _ (left-injective p)))
  opposite-distinct set-I inhabited others (inr (inl (m , f))) p =
    PT.rec Empty.isProp⊥ (λ j → Antipode.Flip.different (j .fst) (f j)
      (sym (funExt⁻ (same-index set-I (λ i → (j : S.OtherAxis I i) → L (j .fst))
        m _ _ (left-injective (right-injective p))) j))) (others m)
  opposite-distinct set-I inhabited others (inr (inr f)) p =
    PT.rec Empty.isProp⊥ (λ i → Antipode.Flip.different i (f i)
      (sym (funExt⁻ (right-injective (right-injective p)) i))) inhabited

  endpoint-ranks-apart : (e : Edges) (b : Bool)
    → ¬ (rank (K.endpoint presentation e b) ≡ rank (K.endpoint presentation e (Cubical.Data.Bool.not b)))
  endpoint-ranks-apart (inl e) true = neq₀₁
  endpoint-ranks-apart (inl e) false = neq₁₀
  endpoint-ranks-apart (inr (inl e)) true = neq₁₂
  endpoint-ranks-apart (inr (inl e)) false = neq₂₁
  endpoint-ranks-apart (inr (inr e)) true = neq₀₂
  endpoint-ranks-apart (inr (inr e)) false = neq₂₀

  opposite-nonincident : (v : Vertex) → ¬ K.incident presentation v (opposite v)
  opposite-nonincident v ((e , b) , p) = endpoint-ranks-apart e b
    (cong (λ z → rank (z .fst)) p ∙ sym (rank-opposite v)
      ∙ sym (cong (λ z → rank (z .snd)) p))
