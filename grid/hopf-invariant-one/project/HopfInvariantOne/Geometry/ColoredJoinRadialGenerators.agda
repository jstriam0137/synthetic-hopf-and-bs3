{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialGenerators where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; 0ₕ; 0ₕ∙; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinTotalCochainRead as Read
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R
import HopfInvariantOne.Geometry.ColoredJoinModTwoRadialChart as Coeff
import HopfInvariantOne.Geometry.ColoredJoinRadialLayer as Layer

private
  realizes : (P : Type₀) (s t : ℕ) → Coeff.actual P s t .fst ≡ R.Cohomology.radial P ℤ/2 s t
  realizes P s zero = refl
  realizes P s (suc t) = refl

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (u : L.Label m s) (g : L.At.Total B b₀ u → EM ℤ/2 t) where
  module H = Layer.At B b₀ m s t using (P; module C; module X; coordinates; on-cell)
  module A = R.Cohomology (H.P u) ℤ/2 s t
  ψ = λ (p : H.P u) → A.scalar .fst .fst (g p)
  module T = Read.At B b₀ m s (s + t) u ℤ/2 ψ using (module Q; diagonal; off-diagonal)
  class : coHomRed (s + t) ℤ/2 H.X.Layer
  class = ST.∣ T.Q.total ∣₂
  private
    image : (v : L.Label m s) → coHom t ℤ/2 (H.P v)
    image v = H.coordinates .fst .fst class v
    inject : (v : L.Label m s) (x y : coHom t ℤ/2 (H.P v)) →
      Coeff.actual (H.P v) s t .fst .fst x ≡ Coeff.actual (H.P v) s t .fst .fst y → x ≡ y
    inject v = isoFunInjective (equivToIso (Coeff.actual (H.P v) s t .fst))
  abstract
    diagonal : H.coordinates .fst .fst class u ≡ ST.∣ g ∣₂
    diagonal = inject u (image u) ST.∣ g ∣₂ (H.on-cell class u ∙ cong ST.∣_∣₂ T.diagonal
      ∙ sym (cong (λ e → e .fst ST.∣ g ∣₂) (realizes (H.P u) s t)))

    off-diagonal : (v : L.Label m s) → (u ≡ v → ⊥) → H.coordinates .fst .fst class v ≡ 0ₕ t
    off-diagonal v neq = inject v (image v) (0ₕ t) (H.on-cell class v ∙ cong ST.∣_∣₂ (T.off-diagonal v neq)
      ∙ sym (IsGroupHom.pres1 (Coeff.actual (H.P v) s t .snd)))

module Row (B : Type₀) (b₀ : B) (m s t : ℕ) (u : L.Label m s) where
  module H = Layer.At B b₀ m s t using (P; module X; coordinates)
  module A (g : H.P u → EM ℤ/2 t) = At B b₀ m s t u g using (module T; diagonal; off-diagonal)
  insert : coHom t ℤ/2 (H.P u) → coHomRed (s + t) ℤ/2 H.X.Layer
  insert = ST.map (λ g → A.T.Q.total g)
  abstract
    at-source : (c : coHom t ℤ/2 (H.P u)) → H.coordinates .fst .fst (insert c) u ≡ c
    at-source = ST.elim (λ _ → ST.isSetPathImplicit) A.diagonal
    elsewhere : (v : L.Label m s) → (u ≡ v → ⊥) → (c : coHom t ℤ/2 (H.P u)) →
      H.coordinates .fst .fst (insert c) v ≡ 0ₕ t
    elsewhere v neq = ST.elim (λ _ → ST.isSetPathImplicit) (λ g → A.off-diagonal g v neq)

import HopfInvariantOne.Geometry.ColoredJoinLabelSum as Sum
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomRedGr)

module AllCells (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module H = Layer.At B b₀ m s t using (P; module X; coordinates)
  Source = coHomRedGr (s + t) ℤ/2 H.X.Layer
  module Component (u : L.Label m s) = Row B b₀ m s t u using (insert; at-source; elsewhere)
  module A = Sum.Reconstruct m s Source (λ u → coHomGr t ℤ/2 (H.P u)) H.coordinates using (assemble)
  generator : Source .fst → L.Label m s → Source .fst
  generator x u = Component.insert u (H.coordinates .fst .fst x u)
  abstract
    decompose : (x : Source .fst) → Sum.sum m s Source (generator x) ≡ x
    decompose x = A.assemble x (generator x) (λ u → Component.at-source u (H.coordinates .fst .fst x u))
      (λ u v p → Component.elsewhere u v p (H.coordinates .fst .fst x u))
