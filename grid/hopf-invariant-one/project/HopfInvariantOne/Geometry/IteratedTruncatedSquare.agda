{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.IteratedTruncatedSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (second-in-isEquiv-comp→isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.IteratedCoefficientSquare as Q
open import HopfInvariantOne.Geometry.IteratedCoefficientEquivalence using (raise-equiv)

truncated-equiv : {A B : Type₀} (f : A → B) → isEquiv f → isEquiv (ST.map f)
truncated-equiv f e = isoToEquiv (ST.setTruncIso (equivToIso (f , e))) .snd

module At (A B : ℕ → Pointed₀) (a : (i : ℕ) → A i →∙ Ω (A (suc i))) (b : (i : ℕ) → B i →∙ Ω (B (suc i)))
  (f : (i : ℕ) → A i →∙ B i) (square : (p : ℕ) → b p ∘∙ f p ≡ Ω→ (f (suc p)) ∘∙ a p)
  (source : (i : ℕ) → isEquiv (a i .fst)) (target : (i : ℕ) → isEquiv (b i .fst)) where
  module D = Q.Diagram A B a b f square

  diagonal : isEquiv (ST.map (f 0 .fst)) → (p : ℕ) → isEquiv (ST.map (Q.lift-map p (f p) .fst))
  diagonal unit p = second-in-isEquiv-comp→isEquiv (ST.map (Q.raise A a p .fst)) (ST.map (Q.lift-map p (f p) .fst))
    (λ x → ST.map (Q.raise B b p .fst) (ST.map (f 0 .fst) x)) (truncated-equiv _ (raise-equiv A a source p))
    (compEquiv (ST.map (f 0 .fst) , unit) (ST.map (Q.raise B b p .fst) , truncated-equiv _ (raise-equiv B b target p)) .snd)
    (funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ x → cong ST.∣_∣₂ (cong (λ h → h .fst x) (D.iterated p))))
