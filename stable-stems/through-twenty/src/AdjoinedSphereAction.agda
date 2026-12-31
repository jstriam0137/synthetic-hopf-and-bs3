{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module AdjoinedSphereAction where

-- Adjunction turns precomposition into precomposition by a suspension.
-- The first arrow may be given by its homotopy class. This lets a
-- primitive bottom-sphere lift be used without choosing a strict inverse.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as T using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SevenFibreHopf using (module Adj)
import StemSeven.EtaPre as P

module At (m d : ℕ) (g : S₊∙ (suc m) →∙ Ω (S₊∙ (suc (suc d)))) where
  module A = Adj (S₊∙ (suc d))
  v = botᵣ {A = S₊∙ (suc d)} (suc m) g

  module On (n : ℕ) where
    U = π'Gr n (S₊∙ (suc m))
    E = suspMapπ'Hom {A = S₊∙ (suc m)} n
    read = compGroupHom (π'∘∙Hom n g) (A.up n)

    abstract
      formula : (x : fst U) → fst read x ≡ fst (π'∘∙Hom (suc n) v) (fst E x)
      formula = T.elim (λ _ → T.isSetPathImplicit) λ u → cong ∣_∣₂
        (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , rUnit refl)
        ∙ cong (v ∘∙_) (P.With.to-normal u))

      replace : (f : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc d))) → ∣ v ∣₂ ≡ ∣ f ∣₂ →
        (x : fst U) → fst read x ≡ fst (π'∘∙Hom (suc n) f) (fst E x)
      replace f e = T.elim (λ _ → T.isSetPathImplicit) λ u →
        formula ∣ u ∣₂ ∙ cong (T.map (_∘∙ suspMap n u)) e
