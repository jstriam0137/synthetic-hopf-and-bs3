{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderRegradedChain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; isSetℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.LoopedCofiberLayerChain as L
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Continuation.ReaderRegradedPull as R

module At {A B C U V W : Pointed₀} (f : A →∙ B) (g : B →∙ C) (p : U →∙ V) (q : V →∙ W) (l : ℕ)
  (a : A →∙ (Ω^ l) U) (b : B →∙ (Ω^ l) V) (c : C →∙ (Ω^ l) W)
  (e : Ω^→ l p ∘∙ a ≡ b ∘∙ f) (s : Ω^→ l q ∘∙ b ≡ c ∘∙ g) (d : ℕ) where
  private
    P = cofib∙ (p .fst)
    Q = cofib∙ (q .fst)
    module S = R.At f p l a b e
    module T = R.At g q l b c s
    module M' = M.Square f p l a b e
    d₀ = Geo.Differential.differential f g ℤ/2 d .fst
    d₁ : (j : ℕ) → coHomRed j ℤ/2 P → coHomRed (suc j) ℤ/2 Q
    d₁ j = Geo.Differential.differential p q ℤ/2 j .fst

  abstract
    chain : {j : ℕ} (u : j ≡ l + d) (v : suc j ≡ l + suc d) (x : coHomRed j ℤ/2 P) →
      T.pull (suc d) v .fst (d₁ j x) ≡ d₀ (S.pull d u .fst x)
    chain {j} u = J (λ j h → (v : suc j ≡ l + suc d) (x : coHomRed j ℤ/2 P) →
      T.pull (suc d) v .fst (d₁ j x) ≡ d₀ (S.pull d (sym h) .fst x))
      (λ v x → cong (λ z → T.pull (suc d) z .fst (d₁ (l + d) x)) (isSetℕ _ _ v (sym (+-suc l d)))
        ∙ L.At.chain f g p q l a b c e s d x ∙ cong (λ z → d₀ (M'.pull d .fst z)) (sym (transportRefl x))) (sym u)
