{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineAxes where

-- For each one-variable restriction the three fixed join slots
-- are S³. Their twelve suspensions allow the prescribed map at o
-- to extend by a fibrewise pinch multiple of the identity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp∙; toSusp)
import Cubical.HITs.Join as Jn
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-compose; map-homotopy; map-equiv)
open import DiagonalTorus using (T; Line; o)
open import StemSeven.ProjectiveExtension using (module CP; circle)
open import JoinSlots
import JoinExtension as Pinch
import JoinFourDegree as Four
open import LineCP3 using (Family; chart)
open import LineBoundary using (Q; L; u₀)
import LineBoundary
open import LineSuspensions using (circle-chart; iterate)

X Z : T → Type₀
X x = Q' 14 (Line x)
Z x = Q' 2 (Line x)

Comparison : Type₀
Comparison = (z : CP.HP 4) → X (fst z) → four (Z (fst z))

module B = LineBoundary.On X circle-chart

quad-chart : four (Z o) ≃ S₊ 15
quad-chart = compEquiv (map-equiv (map-equiv (map-equiv chart chart) chart) chart) Four.chart

private
  variable U V W Y A A′ A″ N N′ N″ : Type₀
  S = S₊ 3

  quad : (U → S) → (V → S) → (W → S) → (Y → S) →
    Jn.join (Jn.join (Jn.join U V) W) Y → Four.U₄
  quad p q r s = Jn.join→ (Jn.join→ (Jn.join→ p q) r) s

  convert : (Z o → U) → (Z o → V) → (Z o → W) → (Z o → Y) →
    four (Z o) → Jn.join (Jn.join (Jn.join U V) W) Y
  convert p q r s = Jn.join→ (Jn.join→ (Jn.join→ p q) r) s

  abstract
    combine : (p : A → A′) (q : N → N′) (p′ : A′ → A″) (q′ : N′ → N″)
      {f : A → A″} {g : N → N″}
      (e : (x : A) → p′ (p x) ≡ f x) (h : (x : N) → q′ (q x) ≡ g x)
      (z : Jn.join A N) → Jn.join→ p′ q′ (Jn.join→ p q z) ≡ Jn.join→ f g z
    combine p q p′ q′ e h z = map-compose p q p′ q′ z ∙ map-homotopy e h z

    fuse : (p : Z o → U) (q : Z o → V) (r : Z o → W) (s : Z o → Y)
      (p′ : U → S) (q′ : V → S) (r′ : W → S) (s′ : Y → S)
      {a b c d : Z o → S}
      (ep : (x : Z o) → p′ (p x) ≡ a x) (eq : (x : Z o) → q′ (q x) ≡ b x)
      (er : (x : Z o) → r′ (r x) ≡ c x) (es : (x : Z o) → s′ (s x) ≡ d x)
      (z : four (Z o)) → quad p′ q′ r′ s′ (convert p q r s z) ≡ quad a b c d z
    fuse p q r s p′ q′ r′ s′ ep eq er es =
      combine (Jn.join→ (Jn.join→ p q) r) s (Jn.join→ (Jn.join→ p′ q′) r′) s′
        (combine (Jn.join→ p q) r (Jn.join→ p′ q′) r′ (combine p q p′ q′ ep eq) er) es

  unit : Four.U₄ → L
  unit = toSusp (S₊∙ 15) ∘ fst Four.chart

  abstract
    axis : (H : Type₀ → Type₀) (e : (Y : Type₀) → H Y ≃ Q' 12 Y)
      (v : (z : CP.HP 3) → H (Z (fst z)) → Four.U₄) (j : X o → H (Z o))
      (f : Q → X o → L) → ((u : Q) (x : X o) → unit (v (o , u) (j x)) ≡ f u x) →
      B.Covers f
    axis H e v j f p = PT.map (λ { (G , b) →
      (λ z x → unit (v z (invEq (e (Z (fst z))) (G (fst z) x)))) , λ u → funExt λ x →
        cong (unit ∘ v (o , u)) (cong (invEq (e (Z o))) (funExt⁻ b x)
          ∙ retEq (e (Z o)) (j x)) ∙ p u x })
      (Pinch.extend (λ x → Susp∙ (Q' 12 (Line x))) o (iterate 13 circle) (fst (e (Z o)) ∘ j))

module Assemble (φ : Family) (C : Comparison) where
  φ₀ = φ (pt (CP.HP∙ 3))
  h : S → S
  h = φ₀ ∘ invEq chart
  c₀ = C (pt (CP.HP∙ 4))
  g : S₊ 15 → S₊ 15
  g = fst Four.chart ∘ quad φ₀ φ₀ φ₀ φ₀ ∘ c₀ ∘ invEq circle-chart
  d : S₊ 15 → S₊ 15
  d = fst quad-chart ∘ c₀ ∘ invEq circle-chart

  private
    at : Q → Z o → S
    at u = φ (o , u)

    f : B.Quad
    f i j k l = unit ∘ quad (at i) (at j) (at k) (at l) ∘ c₀
    module A₀ = B.Combine f

    r : (x : Z o) → h (fst chart x) ≡ φ₀ x
    r x = cong φ₀ (retEq chart x)

    abstract
      diag : B.Covers A₀.diag
      diag = PT.∣ (λ z → unit ∘ quad (φ z) (φ z) (φ z) (φ z) ∘ C (CP.inclusion 3 z)) ,
        (λ u → cong (λ z → unit ∘ quad (at u) (at u) (at u) (at u) ∘ C (o , z))
          (Jn.push u refl ∙ sym (Jn.push u₀ refl))) ∣₁

      axis₁ : B.Covers A₀.A
      axis₁ = axis J₁ e₁
        (λ z → quad (φ z) h h h)
        (convert (idfun _) (fst chart) (fst chart) (fst chart) ∘ c₀)
        A₀.A λ u x → cong unit
          (fuse (idfun _) (fst chart) (fst chart) (fst chart)
            (at u) h h h (λ _ → refl) r r r (c₀ x))

      axis₂ : B.Covers A₀.B
      axis₂ = axis J₂ e₂
        (λ z → quad h (φ z) h h)
        (convert (fst chart) (idfun _) (fst chart) (fst chart) ∘ c₀)
        A₀.B λ u x → cong unit
          (fuse (fst chart) (idfun _) (fst chart) (fst chart)
            h (at u) h h r (λ _ → refl) r r (c₀ x))

      axis₃ : B.Covers A₀.C
      axis₃ = axis J₃ e₃
        (λ z → quad h h (φ z) h)
        (convert (fst chart) (fst chart) (idfun _) (fst chart) ∘ c₀)
        A₀.C λ u x → cong unit
          (fuse (fst chart) (fst chart) (idfun _) (fst chart)
            h h (at u) h r r (λ _ → refl) r (c₀ x))

      axis₄ : B.Covers A₀.D₄
      axis₄ = axis J₄ e₄
        (λ z → quad h h h (φ z))
        (convert (fst chart) (fst chart) (fst chart) (idfun _) ∘ c₀)
        A₀.D₄ λ u x → cong unit
          (fuse (fst chart) (fst chart) (fst chart) (idfun _)
            h h h (at u) r r r (λ _ → refl) (c₀ x))

  abstract
    complete : B.Given A₀.fixed
    complete = A₀.complete diag axis₁ axis₂ axis₃ axis₄

    compare : g ≡ (fst Four.chart ∘ Four.quad h ∘ invEq Four.chart) ∘ d
    compare = funExt λ x → let v = c₀ (invEq circle-chart x) in cong (fst Four.chart)
      (sym (fuse (fst chart) (fst chart) (fst chart) (fst chart) h h h h r r r r v)
        ∙ cong (Four.quad h) (sym (retEq Four.chart (convert (fst chart) (fst chart)
          (fst chart) (fst chart) v))))
