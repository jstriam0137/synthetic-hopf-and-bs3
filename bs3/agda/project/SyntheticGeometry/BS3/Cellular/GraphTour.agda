{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.GraphTour where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.S1.Properties as Circle
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W
open import SyntheticGeometry.BS3.Cellular.CircleTour using (tour-by-collapse)

erase-terminal : {ℓ : Level} {X : Type ℓ} {x y z : X}
  (p q : x ≡ y) (t : y ≡ z) → (p ∙ t) ∙ sym (q ∙ t) ≡ p ∙ sym q
erase-terminal {x = x} {y = y} p q t = J
  (λ z t → (p q : x ≡ y) → (p ∙ t) ∙ sym (q ∙ t) ≡ p ∙ sym q)
  (λ p q → cong₂ _∙_ (sym (rUnit p)) (cong sym (sym (rUnit q)))) t p q

counted-tour : (D : R.Diagram ℓ-zero) → PT.∥ S¹ ≃ R.Realization D ∥₁
  → (w : R.Edges D → base ≡ base) (x y : R.Vertices D) (z : R.Realization D)
  → (positive negative : Path (R.Realization D) (G.vertex x) (G.vertex y))
  → (terminal : G.vertex y ≡ z)
  → cong (W.collapse {D = D} w) positive ≡ loop
  → cong (W.collapse {D = D} w) negative ≡ refl
  → isEquiv (Circle.rec (G.vertex x) ((positive ∙ terminal) ∙ sym (negative ∙ terminal)))
counted-tour D circle w x y z positive negative terminal first second =
  tour-by-collapse circle (G.vertex x) ((positive ∙ terminal) ∙ sym (negative ∙ terminal))
    (W.collapse {D = D} w) refl
    (cong (cong (W.collapse {D = D} w)) (erase-terminal positive negative terminal)
      ∙ cong-∙ (W.collapse {D = D} w) positive (sym negative)
      ∙ cong₂ _∙_ first (cong sym second) ∙ sym (rUnit loop))
