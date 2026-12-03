{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.GeometricSquareCartanTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_; _>_; Dichotomyℕ)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
import HopfInvariantOne.Geometry.EMHomotopySupport as EM
import HopfInvariantOne.Geometry.SmashCupCartan as Raw
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup

module At (X Y : Pointed₀) (n m i : ℕ) where
  private
    Z = X ⋀∙ Y
    k = (n + m) + i
    module C = Cup.At X Y using (cross; external-Cartan; pair)
    module M = Raw.Operation n m i using (sum; term; summand)
    H = coHomRedGr k ℤ/2 Z
    module G = AbGroupStr (H .snd)
  cast : {a b : ℕ} → a ≡ b → coHomRed a ℤ/2 Z → coHomRed b ℤ/2 Z
  cast p = ST.map (EM.Support.degree-map ℤ/2 p ∘∙_)
  module On (x : coHomRed n ℤ/2 X) (y : coHomRed m ℤ/2 Y) where
    partial : (j : ℕ) → j ≤ i → H .fst
    partial j le = cast (cartan-summand-degree n m i j le)
      (C.cross (n + (i ∸ j)) (m + j) (SqRed⁺ n (i ∸ j) x) (SqRed⁺ m j y))
    select : (j : ℕ) → (j ≤ i) ⊎ (j > i) → H .fst
    select j (inl le) = partial j le
    select j (inr _) = G.0g
    term : ℕ → H .fst
    term j = select j (Dichotomyℕ j i)
    sum : ℕ → H .fst
    sum zero = G.0g
    sum (suc j) = term j G.+ sum j

  module Reps (f : X →∙ EM∙ ℤ/2 n) (g : Y →∙ EM∙ ℤ/2 m) where
    private
      pair = f ⋀→∙ g
      module V = On ST.∣ f ∣₂ ST.∣ g ∣₂
      read : ((EM∙ ℤ/2 n ⋀∙ EM∙ ℤ/2 m) →∙ EM∙ ℤ/2 k) → H .fst
      read u = ST.∣ u ∘∙ pair ∣₂
      partial : (j : ℕ) (le : j ≤ i) → read (M.summand j le) ≡ V.partial j le
      partial j le = cong ST.∣_∣₂
        (∘∙-assoc e (cup ∘∙ squares) pair ∙ cong (e ∘∙_)
          (∘∙-assoc cup squares pair ∙ cong (cup ∘∙_) (sym (⋀→∙-comp f (Sq⁺∙ n (i ∸ j)) g (Sq⁺∙ m j)))))
        where
        e = EM.Support.degree-map ℤ/2 (cartan-summand-degree n m i j le)
        cup = Raw.cup (n + (i ∸ j)) (m + j)
        squares = Sq⁺∙ n (i ∸ j) ⋀→∙ Sq⁺∙ m j
      zero-read : read (const∙ _ _) ≡ G.0g
      zero-read = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM k) refl)
      term : (j : ℕ) → read (M.term j) ≡ V.term j
      term j with Dichotomyℕ j i
      ... | inl le = partial j le
      ... | inr _ = zero-read
    computes : (j : ℕ) → read (M.sum j) ≡ V.sum j
    computes zero = zero-read
    computes (suc j) = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM k) refl)
      ∙ cong₂ G._+_ (term j) (computes j)
  abstract
    formula : (x : coHomRed n ℤ/2 X) (y : coHomRed m ℤ/2 Y) →
      SqRed⁺ (n + m) i (C.cross n m x y) ≡ On.sum x y (suc i)
    formula = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
      C.external-Cartan n m i ST.∣ f ∣₂ ST.∣ g ∣₂ ∙ Reps.computes f g (suc i)
