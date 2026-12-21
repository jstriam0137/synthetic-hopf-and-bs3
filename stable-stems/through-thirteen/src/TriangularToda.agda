{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TriangularToda where

-- A common traversal for a triangular Toda system. The central
-- square need only be filled after precomposition with t.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import HigherStems.TodaNullVariation using (module Adjunct)

module For {A B C J X Y : Pointed₀}
  (a : C →∙ Y) (b : B →∙ Y) (d : J →∙ C) (h : B →∙ C)
  (u : B →∙ B) (r : X →∙ J) (t : A →∙ B) (v : X →∙ A) where

  s = t ∘∙ v
  Fill = (a ∘∙ d) ∘∙ r ≡ const∙ _ _
  Left = a ∘∙ d ≡ const∙ _ _
  Right = d ∘∙ r ≡ h ∘∙ s
  Diagonal = (a ∘∙ h) ∘∙ t ≡ (b ∘∙ u) ∘∙ t
  Lower = b ∘∙ ((u ∘∙ t) ∘∙ v) ≡ const∙ _ _

  abstract
    short : Left → Fill
    short p = cong (_∘∙ r) p ∙ ΣPathP (refl , sym (rUnit refl))

    long : Right → Diagonal → Lower → Fill
    long e q w = ∘∙-assoc a d r ∙ cong (a ∘∙_) e ∙ sym (∘∙-assoc a h s)
      ∙ sym (∘∙-assoc (a ∘∙ h) t v) ∙ cong (_∘∙ v) q
      ∙ ∘∙-assoc (b ∘∙ u) t v ∙ ∘∙-assoc b u s ∙ cong (b ∘∙_) (sym (∘∙-assoc u t v)) ∙ w

  target = ∥ Susp∙ (typ X) →∙ Y ∥₂

  value : ∥ Left ∥₂ → ∥ Right ∥₂ → ∥ Diagonal ∥₂ → ∥ Lower ∥₂ → target
  value l e q w = ST.rec2 ST.squash₂ (λ p r' → ∣ Adjunct.map X Y (sym p ∙ r') ∣₂)
    (ST.map short l) (ST.rec2 ST.squash₂ (λ x y → ST.map (long x y) w) e q)
