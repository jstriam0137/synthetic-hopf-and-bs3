{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteCupWhitehead where

-- A fixed-degree test for the concrete sum of cup columns. The source
-- can have nontrivial components. After the first loop, translation
-- and additivity follow from the path operations of any pointed map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.AdditiveLoopRecognition as W
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)

remove-path : {A B : Type₀} (f : A → B) (a : A) {b : B} (w : f a ≡ b)
  → isEquiv (Ω→ {A = A , a} {B = B , b} (f , w) .fst) → isEquiv {A = a ≡ a} (cong f)
remove-path f a = J (λ b w → isEquiv (Ω→ {A = _ , a} {B = _ , b} (f , w) .fst) → isEquiv {A = a ≡ a} (cong f))
  (λ e → subst isEquiv (funExt λ q → sym (rUnit (cong f q))) e)

criterion : (d : ℕ) {A B : Pointed₀} (f : A →∙ B)
  → isOfHLevel (suc (suc d)) (typ A) → isOfHLevel (suc (suc d)) (typ B)
  → (u : (a : typ A) → typ A ≃ typ A) → ((a : typ A) → u a .fst (pt A) ≡ a)
  → (v : (a : typ A) → typ B ≃ typ B) → ((a x : typ A) → f .fst (u a .fst x) ≡ v a .fst (f .fst x))
  → ((k : ℕ) → k ≤ d → isEquiv (ST.map (lift-map k f .fst))) → isEquiv (f .fst)
criterion zero f source target u origin v h tests =
  compEquiv (invEquiv (ST.setTruncIdempotent≃ source))
    (compEquiv (ST.map (f .fst) , tests 0 zero-≤) (ST.setTruncIdempotent≃ target)) .snd
criterion (suc d) {A} {B} f source target u origin v h tests = At.recognizes (tests 0 zero-≤)
  (remove-path (f .fst) (pt A) (f .snd) (criterion d (Ω→ f)
    (isOfHLevelPath' (suc (suc d)) source _ _) (isOfHLevelPath' (suc (suc d)) target _ _)
    compPathrEquiv (λ a → sym (lUnit a)) (λ a → compPathrEquiv (Ω→ f .fst a))
    (λ a x → Ω→pres∙ f x a) (λ k k≤ → tests (suc k) (suc-≤-suc k≤))))
  where module At = W.At (f .fst) (pt A) u origin v h
