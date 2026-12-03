{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberRightQuotient where

-- The right-factor canonical comparison and its full pointed quotient
-- equation for arbitrary targets. Its left-factor component is the
-- explicit mapping comparison; no homogeneous-target restriction is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; ⋀comm→∙; ⋀CommIso)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal
  using (⋀comm-sq; ⋀comm-sq')
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as CofEquiv
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Natural
import HopfInvariantOne.Geometry.SmashCofiber as Left
import HopfInvariantOne.Geometry.SmashCofiberQuotient as Quotient

module Construction {ℓ : Level} (A : Pointed ℓ)
  {B B' : Pointed ℓ} (g : B →∙ B') where

  right-arrow = idfun∙ A ⋀→∙ g
  left-arrow = g ⋀→∙ idfun∙ A

  Source : Pointed ℓ
  Source = cofib∙ (right-arrow .fst)

  Target : Pointed ℓ
  Target = A ⋀∙ cofib∙ (g .fst)

  private
    module Swap = Natural.Construction right-arrow left-arrow
      ⋀comm→∙ ⋀comm→∙ (⋀comm-sq (idfun∙ A) g)
    module SwapEquiv = CofEquiv.Construction (right-arrow .fst) (left-arrow .fst)
      (isoToEquiv ⋀CommIso) (isoToEquiv ⋀CommIso)
      (λ x i → ⋀comm-sq (idfun∙ A) g i .fst x)
    module L = Quotient.Construction g A
    left-forward = Left.Comparison.forward g A

  swap-equivalence : Source ≃∙ cofib∙ (left-arrow .fst)
  swap-equivalence = SwapEquiv.cofiberEquiv

  forward : Source →∙ Target
  forward = ⋀comm→∙ ∘∙ (left-forward ∘∙ Swap.map)

  private
    inner-quotient : (left-forward ∘∙ Swap.map) ∘∙ Cof.PointedArrow.quotient right-arrow
      ≡ (Cof.PointedArrow.quotient g ⋀→∙ idfun∙ A) ∘∙ ⋀comm→∙
    inner-quotient =
      ∘∙-assoc left-forward Swap.map (Cof.PointedArrow.quotient right-arrow)
      ∙ cong (left-forward ∘∙_) Swap.quotient-square
      ∙ sym (∘∙-assoc left-forward (Cof.PointedArrow.quotient left-arrow) ⋀comm→∙)
      ∙ cong (_∘∙ ⋀comm→∙) L.forward-quotient

  forward-quotient : forward ∘∙ Cof.PointedArrow.quotient right-arrow
    ≡ idfun∙ A ⋀→∙ Cof.PointedArrow.quotient g
  forward-quotient =
    ∘∙-assoc ⋀comm→∙ (left-forward ∘∙ Swap.map) (Cof.PointedArrow.quotient right-arrow)
    ∙ cong (⋀comm→∙ ∘∙_) inner-quotient
    ∙ sym (⋀comm-sq' (idfun∙ A) (Cof.PointedArrow.quotient g))

  postcompose-quotient : {Z : Pointed ℓ} (u : Target →∙ Z)
    → (u ∘∙ forward) ∘∙ Cof.PointedArrow.quotient right-arrow
      ≡ u ∘∙ (idfun∙ A ⋀→∙ Cof.PointedArrow.quotient g)
  postcompose-quotient u = ∘∙-assoc u forward (Cof.PointedArrow.quotient right-arrow)
    ∙ cong (u ∘∙_) forward-quotient
