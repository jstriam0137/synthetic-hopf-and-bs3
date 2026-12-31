{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoherentProbeTracks where

-- Two concrete sections agree on every track except slot 3.
-- The same path on the base transports all the retained tracks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import ProbeUpperAlignment using (L)
open import ProbeThirdTracks using (Other)
import ProbeUpperAlignment

module Over {B : Pointed₀} (q : B →∙ L) where
  open ProbeUpperAlignment.On q using (Y; slice; part)
  Same : (x y : typ Y) → Type
  Same x y = Σ[ p ∈ fst x ≡ fst y ] ((i : Fin 10) → Other (fst i) →
    PathP (λ t → slice i (p t)) (part x i) (part y i))

  identity : (x : typ Y) → Same x x
  identity x = refl , λ _ _ → refl
  path : {x y : typ Y} → x ≡ y → Same x y
  path p = cong fst p , (λ i _ t → part (p t) i)

  trans : {x y z : typ Y} → Same x y → Same y z → Same x z
  trans (p , a) (r , b) = (p ∙ r) , λ i h → compPathP' {B = slice i} {p = p} {q = r} (a i h) (b i h)

  reverse : {x y : typ Y} → Same x y → Same y x
  reverse (p , a) = sym p , λ i h t → a i h (~ t)
