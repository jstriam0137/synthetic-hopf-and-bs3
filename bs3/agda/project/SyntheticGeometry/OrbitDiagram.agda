{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.OrbitDiagram where

-- Two cocones over one finite orbit span assemble their actual connected
-- covers.  Flattening recovers the original geometric double pushout.
-- The contraction is an explicit later theorem input; it is not inferred
-- from a cellular matrix, a dimension bound, or a chosen sphere model.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fibration
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ; isOfHLevelTrunc)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Pushout.Flattening
open import Cubical.Homotopy.Connected using (isConnected)
open import SyntheticGeometry.ConnectedCover
import SyntheticGeometry.CoverSpan as Span
import SyntheticGeometry.CoverCocone as Cocone
import SyntheticGeometry.ContractibleBundle as Bundle

private
  variable
    ℓ : Level

module Assembly (n : ℕ) {X Y Z L R : Type ℓ}
  (f : X → Y) (g : X → Z)
  (f-truncated : isOfHLevelFun n f) (g-truncated : isOfHLevelFun n g)
  (l : Pushout f g → L) (r : Pushout f g → R)
  (left-y-truncated : isOfHLevelFun n (l ∘ inl))
  (left-z-truncated : isOfHLevelFun n (l ∘ inr))
  (right-y-truncated : isOfHLevelFun n (r ∘ inl))
  (right-z-truncated : isOfHLevelFun n (r ∘ inr)) where

  module S = Span.Descent n f g f-truncated g-truncated
  module Left = Cocone.Cocone n f g f-truncated g-truncated l
    left-y-truncated left-z-truncated
  module Right = Cocone.Cocone n f g f-truncated g-truncated r
    right-y-truncated right-z-truncated

  overlap-equivalence : (b : S.Base)
    → Cover (suc n) L (Left.cocone-base b) ≃ Cover (suc n) R (Right.cocone-base b)
  overlap-equivalence b = compEquiv (invEquiv (Left.cocone-equiv b)) (Right.cocone-equiv b)

  module D = FlatteningLemma Left.cocone-base Right.cocone-base
    (Cover (suc n) L) (Cover (suc n) R) overlap-equivalence

  Base : Type ℓ
  Base = Pushout Left.cocone-base Right.cocone-base

  Family : Base → Type ℓ
  Family = D.E

  geometric-total : Type ℓ
  geometric-total = Pushout l r

  private
    middle-equivalence : (Σ S.Base (λ b → Cover (suc n) L (Left.cocone-base b)))
      ≃ Pushout f g
    middle-equivalence = compEquiv
      (Σ-cong-equiv-snd λ b → invEquiv (Left.cocone-equiv b)) S.total-equiv

    left-equivalence : Σ (∥ L ∥ (suc n)) (Cover (suc n) L) ≃ L
    left-equivalence = invEquiv (Fibration.totalEquiv ∣_∣ₕ)

    right-equivalence : Σ (∥ R ∥ (suc n)) (Cover (suc n) R) ≃ R
    right-equivalence = invEquiv (Fibration.totalEquiv ∣_∣ₕ)

    left-square : left-equivalence .fst ∘ D.Σf ≡ l ∘ middle-equivalence .fst
    left-square = funExt λ { (b , t) → sym (cong fst (secEq (Left.cocone-equiv b) t)) }

    right-square : right-equivalence .fst ∘ D.Σg ≡ r ∘ middle-equivalence .fst
    right-square = refl

  total-equivalence : Σ Base Family ≃ geometric-total
  total-equivalence = compEquiv D.flatten
    (pushoutEquiv D.Σf D.Σg l r middle-equivalence
      left-equivalence right-equivalence left-square right-square)

  total-left : (b : ∥ L ∥ (suc n)) (t : Cover (suc n) L b)
    → total-equivalence .fst (inl b , t) ≡ inl (t .fst)
  total-left b t = refl

  total-right : (b : ∥ R ∥ (suc n)) (t : Cover (suc n) R b)
    → total-equivalence .fst (inr b , t) ≡ inr (t .fst)
  total-right b t = refl

  family-connected : (b : Base) → isConnected (suc n) (Family b)
  family-connected (inl b) = truncation-unit-connected (suc n) b
  family-connected (inr b) = truncation-unit-connected (suc n) b
  family-connected (push b i) =
    isProp→PathP {B = λ i → isConnected (suc n) (Family (push b i))}
      (λ _ → isPropIsContr)
      (truncation-unit-connected (suc n) (Left.cocone-base b))
      (truncation-unit-connected (suc n) (Right.cocone-base b)) i

  total-contractible : isContr geometric-total → isContr (Σ Base Family)
  total-contractible = isOfHLevelRespectEquiv 0 (invEquiv total-equivalence)

  module Pointed (l₀ : L) where
    base-point : Base
    base-point = inl ∣ l₀ ∣ₕ

    fiber-point : Family base-point
    fiber-point = l₀ , refl

    Base∙ : Pointed ℓ
    Base∙ = Base , base-point

    base-connected : isContr geometric-total → isConnected 2 Base
    base-connected contract .fst = ∣ base-point ∣ₕ
    base-connected contract .snd = Trunc.elim
      (λ b → isOfHLevelPath 2 (isOfHLevelTrunc 2) ∣ base-point ∣ₕ b)
      (λ b → Trunc.rec
        (isProp→isOfHLevelSuc n (isOfHLevelTrunc 2 ∣ base-point ∣ₕ ∣ b ∣ₕ))
        (λ t → cong (λ (z : Σ Base Family) → ∣_∣ₕ {n = 2} (z .fst))
          (isContr→isProp (total-contractible contract) (base-point , fiber-point) (b , t)))
        (family-connected b .fst))

    loops-as-left-cover : isContr geometric-total
      → ((base-point ≡ base-point) , refl) ≃∙
        (Cover (suc n) L ∣ l₀ ∣ₕ , (l₀ , refl))
    loops-as-left-cover contract =
      Bundle.loops-of-contractible-bundle Family base-point fiber-point (total-contractible contract)

    loops-map : (contract : isContr geometric-total)
      → loops-as-left-cover contract .fst .fst ≡ (λ p → subst Family p fiber-point)
    loops-map contract = refl
