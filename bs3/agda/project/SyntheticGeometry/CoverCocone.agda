{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.CoverCocone where

-- Connected-cover descent for a cocone over a span.  The comparison
-- equivalence is constructed from the actual map on the original pushout.
-- Its first coordinate computes to that map, so no independent geometric
-- comparison or unrelated fibre certificate is supplied as an input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Pushout
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.ConnectedCover
open import SyntheticGeometry.ConnectedTruncated
open import SyntheticGeometry.TruncatedMaps
open import SyntheticGeometry.CoverSpan

private
  variable
    ℓ ℓ' : Level

module Cocone (n : ℕ) {X Y Z : Type ℓ} {T : Type ℓ'}
  (f : X → Y) (g : X → Z)
  (f-truncated : isOfHLevelFun n f)
  (g-truncated : isOfHLevelFun n g)
  (k : Pushout f g → T)
  (left-truncated : isOfHLevelFun n (k ∘ inl))
  (right-truncated : isOfHLevelFun n (k ∘ inr)) where

  module S = Descent n f g f-truncated g-truncated

  underlying : (b : S.Base) → S.Family b → T
  underlying b t = k (S.total-equiv .fst (b , t))

  restrict : (b : S.Base) → ∥ S.Family b ∥ (suc n) → ∥ T ∥ (suc n)
  restrict b = Trunc.rec (isOfHLevelTrunc (suc n))
    (λ t → ∣ underlying b t ∣ₕ)

  cocone-base : S.Base → ∥ T ∥ (suc n)
  cocone-base b = restrict b (S.family-connected b .fst)

  cocone-map : (b : S.Base) → S.Family b
    → Cover (suc n) T (cocone-base b)
  cocone-map b t = underlying b t ,
    sym (cong (restrict b) (S.family-connected b .snd ∣ t ∣ₕ))

  abstract
    faces-truncated : (b : S.Base) → isOfHLevelFun n (underlying b)
    faces-truncated (inl y) = subst (isOfHLevelFun n)
      (funExt (λ t → sym (cong k (S.total-left y t))))
      (truncated-composite n (λ (t : Cover (suc n) Y y) → t .fst)
        (k ∘ inl) (cover-projection-truncated n y) left-truncated)
    faces-truncated (inr z) = subst (isOfHLevelFun n)
      (funExt (λ t → sym (cong k (S.total-right z t))))
      (truncated-composite n (λ (t : Cover (suc n) Z z) → t .fst)
        (k ∘ inr) (cover-projection-truncated n z) right-truncated)
    faces-truncated (push x i) =
      isProp→PathP {B = λ i → isOfHLevelFun n (underlying (push x i))}
        (λ _ → isPropΠ (λ _ → isPropIsOfHLevel n))
        (faces-truncated (inl (Trunc.map f x)))
        (faces-truncated (inr (Trunc.map g x))) i

    cocone-map-is-equiv : (b : S.Base) → isEquiv (cocone-map b)
    cocone-map-is-equiv b = connected-truncated-is-equiv n (cocone-map b)
      (truncated-left-cancel n (cocone-map b) fst
        (cover-projection-truncated n (cocone-base b))
        (faces-truncated b))
      (S.family-connected b)
      (truncation-unit-connected (suc n) (cocone-base b))

  cocone-equiv : (b : S.Base)
    → S.Family b ≃ Cover (suc n) T (cocone-base b)
  cocone-equiv b = cocone-map b , cocone-map-is-equiv b

  cocone-total-beta : (b : S.Base) (t : S.Family b)
    → cocone-equiv b .fst t .fst ≡ k (S.total-equiv .fst (b , t))
  cocone-total-beta b t = refl
