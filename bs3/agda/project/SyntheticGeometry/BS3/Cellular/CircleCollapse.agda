{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.CircleCollapse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.S1.Properties as Circle
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.Cellular.CircleTour as T

detects : {X : Type} (circle : PT.∥ S¹ ≃ X ∥₁) (x y : X)
  (positive negative : x ≡ y) (collapse : X → S¹)
  (point : collapse x ≡ base) (end : collapse y ≡ base)
  → PathP (λ i → point i ≡ end i) (cong collapse positive) loop
  → PathP (λ i → point i ≡ end i) (cong collapse negative) refl
  → isEquiv collapse
detects {X = X} circle x y positive negative collapse point end first second =
  rCancelIsEquiv collapse tour composite-is-equiv tour-is-equiv
  where
  tour : S¹ → X
  tour = Circle.rec x (positive ∙ sym negative)
  whole-generator : PathP (λ i → point i ≡ point i)
    (cong collapse (positive ∙ sym negative)) loop
  whole-generator = toPathP {A = λ i → point i ≡ point i}
    (cong (transport (λ i → point i ≡ point i)) (cong-∙ collapse positive (sym negative))
      ∙ fromPathP {A = λ i → point i ≡ point i} (λ i → first i ∙ sym (second i))
      ∙ sym (rUnit loop))
  tour-is-equiv : isEquiv tour
  tour-is-equiv = T.tour-by-collapse circle x (positive ∙ sym negative) collapse point whole-generator
  composite-path : (λ z → collapse (tour z)) ≡ (λ z → z)
  composite-path = T.rec-eta (λ z → collapse (tour z))
    ∙ cong (λ (z : Σ[ a ∈ S¹ ] (a ≡ a)) → Circle.rec (z .fst) (z .snd))
      (ΣPathP (point , whole-generator))
    ∙ sym (T.rec-eta (λ z → z))
  composite-is-equiv : isEquiv (λ z → collapse (tour z))
  composite-is-equiv = subst isEquiv (sym composite-path) (idEquiv S¹ .snd)

