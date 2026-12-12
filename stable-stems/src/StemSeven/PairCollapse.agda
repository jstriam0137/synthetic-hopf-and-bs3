{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PairCollapse where

-- Interchange two independent cones. This turns a pair of consecutive
-- cells modulo the lower skeleton into a single mapping cone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.Pushout
open import StemSeven.CellCollapse public

inc : {A B : Type₀} (u : A → B) → B → cofib u
inc u = inr

module Change {A B C : Type₀} (f : A → B) (g : C → B) where
  switch : cofib (inc f ∘ g) → cofib (inc g ∘ f)
  switch (inl tt) = inr (inl tt)
  switch (inr (inl tt)) = inl tt
  switch (inr (inr x)) = inr (inr x)
  switch (inr (push a i)) = push a i
  switch (push b i) = inr (push b i)

private
  twice : {A B C : Type₀} (f : A → B) (g : C → B) (x : cofib (inc f ∘ g)) →
    Change.switch g f (Change.switch f g x) ≡ x
  twice f g (inl tt) = refl
  twice f g (inr (inl tt)) = refl
  twice f g (inr (inr x)) = refl
  twice f g (inr (push a i)) = refl
  twice f g (push b i) = refl

exchange : {A B C : Type₀} (f : A → B) (g : C → B) →
  cofib (inc f ∘ g) ≃ cofib (inc g ∘ f)
exchange f g = isoToEquiv (iso (Change.switch f g) (Change.switch g f)
  (twice g f) (twice f g))

module Under {A B : Type₀} (u : A → B) where
  private
    t : A → Unit
    t _ = tt
    e : cofib (inc u) ≃ Pushout {C = Pushout u t} (λ _ → tt) inl
    e = pushoutEquiv' (λ _ → tt) (inc u) (λ _ → tt) inl (idEquiv _) (idEquiv _) (symPushout t u) refl refl
    last : Pushout t t ≃ Susp A
    last = isoToEquiv PushoutSuspIsoSusp

  sphere : cofib (inc u) ≃ Susp A
  sphere = compEquiv e (compEquiv (isoToEquiv (PushoutDistr.PushoutDistrIso (λ _ → tt) u t))
    (compEquiv (symPushout t t) last))

  law : (x : cofib u) → fst sphere (inr x) ≡ collapse x
  law (inl tt) = refl
  law (inr b) = refl
  law (push a i) = refl

pair : {A B C : Type₀} (u : A → B) (v : C → cofib u) →
  cofib (inc v ∘ inc u) ≃ cofib (collapse ∘ v)
pair u v = compEquiv (exchange v (inc u))
  (pushoutEquiv' (λ _ → tt) (inc (inc u) ∘ v) (λ _ → tt) (collapse ∘ v) (idEquiv _) (idEquiv _) (Under.sphere u)
    refl (funExt (Under.law u ∘ v)))
