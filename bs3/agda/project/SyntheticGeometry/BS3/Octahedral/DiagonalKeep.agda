{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalKeep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; _≟_; true≢false; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (other; other-index; other-retraction)
import SyntheticGeometry.Cellular.CapLabels as C
open import SyntheticGeometry.Cellular.FlagSubcomplex
open import SyntheticGeometry.BS3.Octahedral.Consensus
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.DiagonalColor
open import SyntheticGeometry.BS3.Octahedral.CapCoordinates using (diagonal-keep; diagonal-cap-contractible)

all-two : (m : S.Axis) (w : S.OtherAxis S.Axis m → Bool) (b : Bool)
  → w (other m false) ≡ b → w (other m true) ≡ b
  → (j : S.OtherAxis S.Axis m) → w j ≡ b
all-two m w b p q j = sym (cong w (other-retraction m j)) ∙ cases (other-index m j)
  where
  cases : (i : Bool) → w (other m i) ≡ b
  cases false = p
  cases true = q

all-three : (f : S.Axis → Bool) (b : Bool)
  → f S.x₀ ≡ b → f S.x₁ ≡ b → f S.x₂ ≡ b → (j : S.Axis) → f j ≡ b
all-three f b p q r S.x₀ = p
all-three f b p q r S.x₁ = q
all-three f b p q r S.x₂ = r

-- The consensus test may use any finite enumeration.  The readback proof
-- uses its universal property, so no chosen enumeration has to compute.
module Standard (finite : Counted S.Axis) (inhabited : PT.∥ S.Axis ∥₁)
  (finite-other : (m : S.Axis) → Counted (S.OtherAxis S.Axis m))
  (inhabited-other : (m : S.Axis) → PT.∥ S.OtherAxis S.Axis m ∥₁) where

  module K = Coloring S.Axis (λ _ → Bool) Bool finite inhabited
    finite-other inhabited-other _≟_ (λ _ b → b)

  abstract
    edge-keep : (s : Bool) (m : S.Axis) (w : S.OtherAxis S.Axis m → Bool)
      → C.keep _≟_ K.color s (inr (inl (m , w))) ≡ diagonal-keep s (inr (inl (m , w)))
    edge-keep true m w with w (other m false) | inspect w (other m false) | w (other m true) | inspect w (other m true)
    ... | true | [ p ]ᵢ | b | [ q ]ᵢ = keep-at _≟_ K.color true (inr (inl (m , w)))
      ∙ K.Edge.kept-member m w true (other m false) p
    ... | false | [ p ]ᵢ | true | [ q ]ᵢ = keep-at _≟_ K.color true (inr (inl (m , w)))
      ∙ K.Edge.kept-member m w true (other m true) q
    ... | false | [ p ]ᵢ | false | [ q ]ᵢ = keep-at _≟_ K.color true (inr (inl (m , w)))
      ∙ K.Edge.omitted-constant m w true false true≢false (all-two m w false p q)
    edge-keep false m w with w (other m false) | inspect w (other m false) | w (other m true) | inspect w (other m true)
    ... | false | [ p ]ᵢ | b | [ q ]ᵢ = keep-at _≟_ K.color false (inr (inl (m , w)))
      ∙ K.Edge.kept-member m w false (other m false) p
    ... | true | [ p ]ᵢ | false | [ q ]ᵢ = keep-at _≟_ K.color false (inr (inl (m , w)))
      ∙ K.Edge.kept-member m w false (other m true) q
    ... | true | [ p ]ᵢ | true | [ q ]ᵢ = keep-at _≟_ K.color false (inr (inl (m , w)))
      ∙ K.Edge.omitted-constant m w false true false≢true (all-two m w true p q)
  
    face-keep : (s : Bool) (f : S.Axis → Bool)
      → C.keep _≟_ K.color s (inr (inr f)) ≡ diagonal-keep s (inr (inr f))
    face-keep true f with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
    ... | true | [ p ]ᵢ | b | [ q ]ᵢ | c | [ r ]ᵢ = keep-at _≟_ K.color true (inr (inr f))
      ∙ K.Face.kept-member f true S.x₀ p
    ... | false | [ p ]ᵢ | true | [ q ]ᵢ | c | [ r ]ᵢ = keep-at _≟_ K.color true (inr (inr f))
      ∙ K.Face.kept-member f true S.x₁ q
    ... | false | [ p ]ᵢ | false | [ q ]ᵢ | true | [ r ]ᵢ = keep-at _≟_ K.color true (inr (inr f))
      ∙ K.Face.kept-member f true S.x₂ r
    ... | false | [ p ]ᵢ | false | [ q ]ᵢ | false | [ r ]ᵢ = keep-at _≟_ K.color true (inr (inr f))
      ∙ K.Face.omitted-constant f true false true≢false (all-three f false p q r)
    face-keep false f with f S.x₀ | inspect f S.x₀ | f S.x₁ | inspect f S.x₁ | f S.x₂ | inspect f S.x₂
    ... | false | [ p ]ᵢ | b | [ q ]ᵢ | c | [ r ]ᵢ = keep-at _≟_ K.color false (inr (inr f))
      ∙ K.Face.kept-member f false S.x₀ p
    ... | true | [ p ]ᵢ | false | [ q ]ᵢ | c | [ r ]ᵢ = keep-at _≟_ K.color false (inr (inr f))
      ∙ K.Face.kept-member f false S.x₁ q
    ... | true | [ p ]ᵢ | true | [ q ]ᵢ | false | [ r ]ᵢ = keep-at _≟_ K.color false (inr (inr f))
      ∙ K.Face.kept-member f false S.x₂ r
    ... | true | [ p ]ᵢ | true | [ q ]ᵢ | true | [ r ]ᵢ = keep-at _≟_ K.color false (inr (inr f))
      ∙ K.Face.omitted-constant f false true false≢true (all-three f true p q r)
  
    keep-readback : (s : Bool) (v : S.Incidence.Vertex S.Axis (λ _ → Bool))
      → C.keep _≟_ K.color s v ≡ diagonal-keep s v
    keep-readback true (inl (j , true)) = refl
    keep-readback true (inl (j , false)) = refl
    keep-readback false (inl (j , true)) = refl
    keep-readback false (inl (j , false)) = refl
    keep-readback s (inr (inl (m , w))) = edge-keep s m w
    keep-readback s (inr (inr f)) = face-keep s f
  
    disks : (s : Bool) → isContr
      (Subcomplex.Realization F.Standard.presentation (C.keep _≟_ K.color s))
    disks s = subst isContr
      (cong (Subcomplex.Realization F.Standard.presentation) (sym (funExt (keep-readback s))))
      (diagonal-cap-contractible s)

