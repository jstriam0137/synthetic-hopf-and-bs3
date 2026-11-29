{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.MarkedEquivalences where

-- Equivalences with two specified rays.  Composition and its full
-- coherence make normalization compatible with arbitrary cap marks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.JoinMaps as JoinMap

Hom : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} → (Bool → X) → (Bool → Y) → Type (ℓ-max ℓ ℓ′)
Hom {X = X} {Y} src dst = Σ[ f ∈ X ≃ Y ] ((b : Bool) → f .fst (src b) ≡ dst b)

compose : ∀ {ℓ ℓ′ ℓ″} {X : Type ℓ} {Y : Type ℓ′} {Z : Type ℓ″}
  {x : Bool → X} {y : Bool → Y} {z : Bool → Z} → Hom x y → Hom y z → Hom x z
compose (f , n) (g , m) = compEquiv f g , λ b → cong (g .fst) (n b) ∙ m b

postcompose-equivalence : ∀ {ℓ ℓ′ ℓ″} {X : Type ℓ} {Y : Type ℓ′} {Z : Type ℓ″}
  {src : Bool → X} {mid : Bool → Y} {dst : Bool → Z}
  (h : Hom mid dst) → Hom src mid ≃ Hom src dst
postcompose-equivalence {X = X} {Y} {Z} {src} {mid} {dst} (h , m) =
  Σ-cong-equiv (isoToEquiv post) λ e → equivΠCod λ b →
    compEquiv (congEquiv h) (compPathrEquiv (m b))
  where
  post : Iso (X ≃ Y) (X ≃ Z)
  post .Iso.fun e = compEquiv e h
  post .Iso.inv e = compEquiv e (invEquiv h)
  post .Iso.sec e = Σ≡Prop (λ f → isPropIsEquiv f) (funExt (λ x → secEq h (e .fst x)))
  post .Iso.ret e = Σ≡Prop (λ f → isPropIsEquiv f) (funExt (λ x → retEq h (e .fst x)))

postcompose-injective : ∀ {ℓ ℓ′ ℓ″} {X : Type ℓ} {Y : Type ℓ′} {Z : Type ℓ″}
  {src : Bool → X} {mid : Bool → Y} {dst : Bool → Z}
  (h : Hom mid dst) {f g : Hom src mid} → compose f h ≡ compose g h → f ≡ g
postcompose-injective h = invEq (congEquiv (postcompose-equivalence h))

functions : ∀ {ℓ ℓ′} {X : Type ℓ} {Y : Type ℓ′} {src : Bool → X} {dst : Bool → Y}
  (f g : Hom src dst) (h : (x : X) → f .fst .fst x ≡ g .fst .fst x)
  (beta : (b : Bool) → h (src b) ∙ g .snd b ≡ f .snd b) → f ≡ g
functions f g h beta i = Σ≡Prop (λ f → isPropIsEquiv f)
  {u = f .fst} {v = g .fst} (funExt h) i ,
  λ b → compPath→Square (beta b ∙ rUnit (f .snd b)) i

associative : ∀ {ℓ₀ ℓ₁ ℓ₂ ℓ₃}
  {X₀ : Type ℓ₀} {X₁ : Type ℓ₁} {X₂ : Type ℓ₂} {X₃ : Type ℓ₃}
  {x₀ : Bool → X₀} {x₁ : Bool → X₁} {x₂ : Bool → X₂} {x₃ : Bool → X₃}
  (f : Hom x₀ x₁) (g : Hom x₁ x₂) (h : Hom x₂ x₃)
  → compose (compose f g) h ≡ compose f (compose g h)
associative (f , n) (g , m) (h , p) i =
  Σ≡Prop (λ f → isPropIsEquiv f)
    {u = compEquiv (compEquiv f g) h} {v = compEquiv f (compEquiv g h)} refl i ,
  λ b → (cong (_∙ p b) (congFunct (h .fst) (cong (g .fst) (n b)) (m b))
    ∙ sym (assoc (cong (h .fst) (cong (g .fst) (n b))) (cong (h .fst) (m b)) (p b))) i

module Join (V : Type₀) where
  on-equivalence : {C D : Type₀} {src : Bool → C} {dst : Bool → D}
    → Hom src dst → Hom (λ b → J.inr {A = V} (src b)) (λ b → J.inr {A = V} (dst b))
  on-equivalence (f , n) = JoinMap.map-equiv (idEquiv V) f , λ b → cong J.inr (n b)

  composition : {C D E : Type₀} {src : Bool → C} {mid : Bool → D} {dst : Bool → E}
    (f : Hom src mid) (g : Hom mid dst)
    → on-equivalence (compose f g) ≡ compose (on-equivalence f) (on-equivalence g)
  composition (f , n) (g , m) = functions _ _
    (λ x → sym (JoinMap.map-compose (λ v → v) (f .fst) (λ v → v) (g .fst) x))
    (λ b → sym (lUnit (cong J.inr (cong (g .fst) (n b)) ∙ cong J.inr (m b)))
      ∙ sym (congFunct J.inr (cong (g .fst) (n b)) (m b)))
