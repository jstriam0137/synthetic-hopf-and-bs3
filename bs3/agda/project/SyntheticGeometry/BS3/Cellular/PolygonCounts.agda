{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.PolygonCounts where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.S1.Base using (base; loop)
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W

doubles : ℕ → ℕ
doubles zero = zero
doubles (suc n) = suc (suc (doubles n))

Avoids : {ℓ : Level} {V : Type ℓ} → (V → V) → V → ℕ → V → Type ℓ
Avoids next start zero x = Unit*
Avoids next start (suc n) x = (¬ x ≡ start) × Avoids next start n (next x)

marker : {ℓ : Level} {V : Type ℓ} → V → Discrete V → V → base ≡ base
marker start decide x with decide x start
... | yes _ = loop
... | no _ = refl
marker-hit : {ℓ : Level} {V : Type ℓ} (start : V) (decide : Discrete V)
  → marker start decide start ≡ loop
marker-hit start decide with decide start start
... | yes _ = refl
... | no p = Empty.rec (p refl)
marker-miss : {ℓ : Level} {V : Type ℓ} (start : V) (decide : Discrete V) (x : V)
  → ¬ x ≡ start → marker start decide x ≡ refl
marker-miss start decide x p with decide x start
... | yes q = Empty.rec (p q)
... | no _ = refl
marked-dart : {ℓ : Level} {V D : Type ℓ} → (D → V) → (D → Bool)
  → V → Discrete V → D → base ≡ base
marked-dart v bit start decide d = if bit d then marker start decide (v d) else refl

module Count {ℓ : Level} (V E D : Type ℓ) (v : D → V) (e : D → E)
  (bit : D → Bool) (out : (V ⊎ E) ≃ D)
  (cv : (x : V) → v (fst out (inl x)) ≡ x)
  (ce : (y : E) → e (fst out (inr y)) ≡ y)
  (setN : isSet (V ⊎ E)) (start : V) (decide : Discrete V) where
  module Directed = W.Directed V E D v e out cv ce
  module Walk = Directed.Walk setN
  after-side : V → V
  after-side x = v (fst out (inr (e (fst out (inl x)))))
  vertex-weight : V → base ≡ base
  vertex-weight = marker start decide
  dart-weight : D → base ≡ base
  dart-weight = marked-dart v bit start decide
  hit : vertex-weight start ≡ loop
  hit = marker-hit start decide
  miss : (x : V) → ¬ x ≡ start → vertex-weight x ≡ refl
  miss = marker-miss start decide

  module Positive (at-corner : (x : V) → bit (fst out (inl x)) ≡ true)
    (at-side : (y : E) → bit (fst out (inr y)) ≡ false) where
    corner-weight : (x : V) → Directed.weight dart-weight (inl x) ≡ vertex-weight x
    corner-weight x = cong (λ b → if b then vertex-weight (v (fst out (inl x))) else refl)
      (at-corner x) ∙ cong vertex-weight (cv x)
    side-weight : (y : E) → Directed.weight dart-weight (inr y) ≡ refl
    side-weight y = cong (λ b → sym (if b then vertex-weight (v (fst out (inr y))) else refl))
      (at-side y)
    pair : (n : ℕ) (x : V) → Walk.sum dart-weight (suc (suc n)) (inl x)
      ≡ vertex-weight x ∙ Walk.sum dart-weight n (inl (after-side x))
    pair n x = Walk.sum-step dart-weight (suc n) (inl x)
      ∙ cong (Directed.weight dart-weight (inl x) ∙_)
          (Walk.sum-step dart-weight n (inr (e (fst out (inl x)))))
      ∙ cong₂ _∙_ (corner-weight x)
      (cong (_∙ Walk.sum dart-weight n (inl (after-side x)))
        (side-weight (e (fst out (inl x))))
        ∙ sym (lUnit (Walk.sum dart-weight n (inl (after-side x)))))
    misses : (n : ℕ) (x : V) → Avoids after-side start n x
      → Walk.sum dart-weight (doubles n) (inl x) ≡ refl
    misses zero x h = Walk.sum-zero dart-weight (inl x)
    misses (suc n) x (p , h) = pair (doubles n) x
      ∙ cong₂ _∙_ (miss x p) (misses n (after-side x) h) ∙ sym (rUnit refl)
    once : (n : ℕ) → Avoids after-side start n (after-side start)
      → Walk.sum dart-weight (doubles (suc n)) (inl start) ≡ loop
    once n h = pair (doubles n) start
      ∙ cong₂ _∙_ hit (misses n (after-side start) h) ∙ sym (rUnit loop)

  module Negative (at-corner : (x : V) → bit (fst out (inl x)) ≡ false)
    (at-side : (y : E) → bit (fst out (inr y)) ≡ true) where
    corner-weight : (x : V) → Directed.weight dart-weight (inl x) ≡ refl
    corner-weight x = cong (λ b → if b then vertex-weight (v (fst out (inl x))) else refl) (at-corner x)
    side-weight : (y : E) → Directed.weight dart-weight (inr y) ≡ sym (vertex-weight (v (fst out (inr y))))
    side-weight y = cong (λ b → sym (if b then vertex-weight (v (fst out (inr y))) else refl)) (at-side y)
    misses : (n : ℕ) (x : V) → Avoids after-side start n (after-side x)
      → Walk.sum dart-weight (doubles n) (inl x) ≡ refl
    misses zero x h = Walk.sum-zero dart-weight (inl x)
    misses (suc n) x (p , h) = Walk.sum-step dart-weight (suc (doubles n)) (inl x)
      ∙ cong (Directed.weight dart-weight (inl x) ∙_)
          (Walk.sum-step dart-weight (doubles n) (inr (e (fst out (inl x)))))
      ∙ cong₂ _∙_ (corner-weight x)
      (cong₂ _∙_ (side-weight (e (fst out (inl x))) ∙ cong sym (miss (after-side x) p))
        (misses n (after-side x) h))
      ∙ sym (lUnit (refl ∙ refl)) ∙ sym (rUnit refl)
