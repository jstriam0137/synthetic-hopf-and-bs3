{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IteratedSquareTest where

-- A nonzero square reaching the only possible nonzero top class
-- in an iterated loop space obstructs a suspension presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; SqRed⁺-cup-suspension)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
open import ThinCohomology using (H; Thin)
open import TripleLoopSquare using (Detected)
open import IteratedCounit

Onto : ℕ → ℕ → Pointed₀ → Type₀
Onto n i X = (y : H (n + i) X) → T.∥ Σ[ x ∈ H n X ] SqRed⁺ n i x ≡ y ∥₁

abstract
  from-thin : (n i : ℕ) (X : Pointed₀) → Thin (0ₕ∙ (n + i) {G = ℤ/2} {A = X}) →
    Detected n i X → Onto n i X
  from-thin n i X thin (x , nz) y = T.rec T.squash₁ (Sum.rec (λ p → Empty.rec (nz p))
    (Sum.rec (λ p → T.∣ 0ₕ∙ n , IsGroupHom.pres1 (snd (SqRed⁺Hom {A = X} n i)) ∙ sym p ∣₁)
      (λ p → T.∣ x , p ∣₁))) (thin (SqRed⁺ n i x) y)

  suspend : (n i : ℕ) (X : Pointed₀) → Onto n i X → Onto (suc n) i (Susp∙ (typ X))
  suspend n i X q y = T.map (λ { (v , e) →
    fst (cup-suspension-red-equivalence {A = X} n) v ,
      SqRed⁺-cup-suspension n i v ∙ cong (fst top) e ∙ secEq top y }) (q (invEq top y))
    where
    top : H (n + i) X ≃ H (suc (n + i)) (Susp∙ (typ X))
    top = cup-suspension-red-equivalence {A = X} (n + i)

  repeat : (k n i : ℕ) (X : Pointed₀) → Onto n i X → Onto (k + n) i (Σ⁺ k X)
  repeat zero n i X q = q
  repeat (suc k) n i X q = suspend (k + n) i (Σ⁺ k X) (repeat k n i X q)

module Test (k n i : ℕ) where
  d = k + n
  t = d + i
  Condition : Pointed₀ → Type₀
  Condition Y = Onto n i (Ω⁺ k Y) ×
    ((x : H d Y) → x ≡ 0ₕ∙ d) × (Σ[ z ∈ H t Y ] ¬ (z ≡ 0ₕ∙ t))

  module At (A : Pointed₀) where
    Y = Σ⁺ k A
    private module C = Functor ℤ/2 t
    g = ε k Y
    split = factor k {A} (idfun∙ Y)
    r = fst split
    abstract
      impossible : Condition Y → ⊥
      impossible (sq , gap , z , live) = T.rec isProp⊥ (λ { (v , p) → live
        (sym (C.compose r g z ∙ cong (λ h → coHomFun∙ t h z) (snd split) ∙ C.identity Y z)
        ∙ cong (coHomFun∙ t r) (sym p)
        ∙ SqRed⁺-natural d i r v ∙ cong (SqRed⁺ d i) (gap _)
        ∙ IsGroupHom.pres1 (snd (SqRed⁺Hom {A = Y} d i))) })
        (repeat k n i (Ω⁺ k Y) sq (coHomFun∙ t g z))
