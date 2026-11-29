{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.MappingPaths where

-- A dependent mapping path with an explicit, full transport readback.
-- Its inverse is constructed from ordinary path induction and path
-- equivalences; the beta rule is equality of complete homotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import SyntheticGeometry.BS3.Physical.MarkedParameterNaturality as Nat

private
  variable ℓX ℓY : Level

forward : {A B : Type ℓX} {Y : Type ℓY} (p : A ≡ B) (f : A → Y) (g : B → Y)
  → PathP (λ i → p i → Y) f g → (x : A) → g (transport p x) ≡ f x
forward p f g q x i = q (~ i) (transport-filler p x (~ i))

private
  pointwise : {A : Type ℓX} {Y : Type ℓY} (f g : A → Y)
    → (f ≡ g) ≃ ((x : A) → f x ≡ g x)
  pointwise f g = isoToEquiv (iso (λ p x i → p i x) funExt (λ _ → refl) (λ _ → refl))
  reverse : {Y : Type ℓY} (x y : Y) → (x ≡ y) ≃ (y ≡ x)
  reverse x y = isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))
  ordinary : {A : Type ℓX} {Y : Type ℓY} (f g : A → Y)
    → (f ≡ g) ≃ ((x : A) → g (transport refl x) ≡ f x)
  ordinary f g = compEquiv (reverse f g) (compEquiv (pointwise g f)
    (equivΠCod (λ x → compPathlEquiv (cong g (transportRefl x)))))
  ordinary-readback : {A : Type ℓX} {Y : Type ℓY} (f g : A → Y) (q : f ≡ g)
    → forward refl f g q ≡ ordinary f g .fst q
  ordinary-readback f g q = funExt (J
    (λ g q → (x : _) → forward refl f g q x
      ≡ cong g (transportRefl x) ∙ sym (cong (λ k → k x) q))
    (λ x → rUnit (cong f (transportRefl x))) q)
  forward-is-equiv : {A B : Type ℓX} {Y : Type ℓY} (p : A ≡ B) (f : A → Y) (g : B → Y)
    → isEquiv (forward p f g)
  forward-is-equiv {Y = Y} p f g = J
    (λ B p → (g : B → Y) → isEquiv (forward p f g))
    (λ g → subst isEquiv (sym (funExt (ordinary-readback f g))) (ordinary f g .snd)) p g

equivalence : {A B : Type ℓX} {Y : Type ℓY} (p : A ≡ B) (f : A → Y) (g : B → Y)
  → PathP (λ i → p i → Y) f g ≃ ((x : A) → g (transport p x) ≡ f x)
equivalence p f g = forward p f g , forward-is-equiv p f g

abstract
  decode : {A B : Type ℓX} {Y : Type ℓY} (p : A ≡ B) (f : A → Y) (g : B → Y)
    → ((x : A) → g (transport p x) ≡ f x) → PathP (λ i → p i → Y) f g
  decode p f g = invEq (equivalence p f g)
  decode-beta : {A B : Type ℓX} {Y : Type ℓY} (p : A ≡ B) (f : A → Y) (g : B → Y)
    (h : (x : A) → g (transport p x) ≡ f x)
    → forward p f g (decode p f g h) ≡ h
  decode-beta p f g = secEq (equivalence p f g)

module Mark {ℓX ℓY : Level} {Y : Type ℓY} (target : Y) where
  Parameters = Σ[ X ∈ Type ℓX ] Σ[ f ∈ (X → Y) ] Σ[ x ∈ X ] (f x ≡ target)
  object : Parameters → Type ℓX
  object = fst
  start : (k : Parameters) → Unit → object k
  start k _ = k .snd .snd .fst
  map : (k : Parameters) → object k → Y
  map k = k .snd .fst
  mark : (k : Parameters) (v : Unit) → map k (start k v) ≡ target
  mark k _ = k .snd .snd .snd
  module Natural = Nat.Family Parameters object Unit Y start (λ _ → target) map mark using (module Along)

marked-naturality : {A B : Type ℓX} {Y : Type ℓY} {f : A → Y} {g : B → Y}
  {x : A} {y : B} {target : Y} {u : f x ≡ target} {v : g y ≡ target}
  (p : A ≡ B) (maps : PathP (λ i → p i → Y) f g) (points : PathP (λ i → p i) x y)
  (marks : PathP (λ i → maps i (points i) ≡ target) u v)
  → forward p f g maps x ∙ u ≡ cong g (fromPathP points) ∙ v
marked-naturality {target = target} p maps points marks =
  Mark.Natural.Along.coherence target (λ i → p i , maps i , points i , marks i) tt
