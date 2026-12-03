{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PointedConeTrackNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
import HopfInvariantOne.Geometry.ProjectedConeSquare as Sq
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

private variable ℓ : Level

point-track : ∀ {X Y : Pointed ℓ} {f g : X →∙ Y} (H : f ≡ g)
  → f .snd ≡ (λ t → H t .fst (pt X)) ∙ g .snd
point-track {X = X} {f = f} = J (λ g H → f .snd ≡ (λ t → H t .fst (pt X)) ∙ g .snd)
  (lUnit (f .snd))

change : ∀ {X Y : Pointed ℓ} {f g : X →∙ Y} (H : f ≡ g)
  {x : typ X} {y : typ Y} (p : pt X ≡ x) (b : g .fst x ≡ y) (q : pt Y ≡ y)
  → PathP (λ t → g .snd t ≡ b t) (cong (g .fst) p) q
  → PathP (λ t → f .snd t ≡ ((λ i → H i .fst x) ∙ b) t) (cong (f .fst) p) q
change {f = f} {g} H {x} p b q sq =
  subst (λ L → PathP (λ t → L t ≡ ((λ i → H i .fst x) ∙ b) t) (cong (f .fst) p) q)
    (sym (point-track H)) (Sq.along H p (g .snd) b q sq)

post-zero : ∀ {X Y Z : Pointed ℓ} (k : Y →∙ Z) (f : X →∙ Y) {x : typ X}
  (p : pt X ≡ x) (b : f .fst x ≡ pt Y)
  → PathP (λ t → f .snd t ≡ b t) (cong (f .fst) p) refl
  → PathP (λ t → (k ∘∙ f) .snd t ≡ (cong (k .fst) b ∙ k .snd) t)
      (cong ((k ∘∙ f) .fst) p) refl
post-zero k f p b sq = Rel.stack (cong (k .fst) (f .snd)) (cong (k .fst) b)
  (k .snd) (k .snd) (cong ((k ∘∙ f) .fst) p) refl refl
  (λ t s → k .fst (sq t s)) (λ t s → k .snd t)

post-changed-zero : ∀ {X Y Z : Pointed ℓ} (k : Y →∙ Z) (g : X →∙ Y) (f : X →∙ Z)
  (H : f ≡ k ∘∙ g) {x : typ X} (p : pt X ≡ x) (b : g .fst x ≡ pt Y)
  → PathP (λ t → g .snd t ≡ b t) (cong (g .fst) p) refl
  → PathP (λ t → f .snd t ≡ (((λ i → H i .fst x) ∙ cong (k .fst) b) ∙ k .snd) t)
      (cong (f .fst) p) refl
post-changed-zero k g f H {x} p b sq =
  subst (λ R → PathP (λ t → f .snd t ≡ R t) (cong (f .fst) p) refl)
    (assoc (λ i → H i .fst x) (cong (k .fst) b) (k .snd))
    (change H p (cong (k .fst) b ∙ k .snd) refl (post-zero k g p b sq))
