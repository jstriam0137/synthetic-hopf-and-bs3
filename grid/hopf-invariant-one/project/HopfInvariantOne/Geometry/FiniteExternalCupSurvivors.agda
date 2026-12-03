{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupSurvivors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isContr→isProp)
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; discreteℕ)
open import Cubical.Data.Empty as Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)
import HopfInvariantOne.Geometry.ExternalCupDiagonalGroups as Diag
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Cup
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H

module At (G : AbGroup ℓ-zero) (n : ℕ) (p : F.Fin n → ℕ) (k : ℕ) where
  module D = Diag.At G using (Group; diagonal; off-diagonal)
  X : F.Fin n → Pointed₀
  X i = EM∙ G (p i)
  module P = H.Domain X k using (coordinates; read)
  Label = Σ[ i ∈ F.Fin n ] (k ≡ p i)
  private
    evaluate : (l : ℕ) (a : k ≡ l) → ((k ≡ l) → G .fst) ≃ G .fst
    evaluate l a = isoToEquiv (iso (λ h → h a) (λ x _ → x) (λ _ → refl) (λ h → funExt λ b → cong h (isSetℕ k l a b)))
  choose-factor : (l : ℕ) → Dec (k ≡ l) → ((k ≡ l) → G .fst) ≃ D.Group k l
  choose-factor l (yes a) = compEquiv (evaluate l a) (compEquiv (D.diagonal k) (pathToEquiv (cong (D.Group k) a)))
  choose-factor l (no bad) = isoToEquiv (iso (λ _ → ST.∣ pt (Loops k (EM∙ G l)) ∣₂)
    (λ _ b → Empty.rec (bad b)) (λ b → isContr→isProp (D.off-diagonal k l bad) _ b)
    (λ h → funExt λ b → Empty.rec (bad b)))
  factor : (i : F.Fin n) → ((k ≡ p i) → G .fst) ≃ D.Group k (p i)
  factor i = choose-factor (p i) (discreteℕ k (p i))
  vector : (Label → G .fst) ≃ ((i : F.Fin n) → D.Group k (p i))
  vector = compEquiv (isoToEquiv (iso (λ h i e → h (i , e)) (λ a t → a (t .fst) (t .snd)) (λ _ → refl) (λ _ → refl)))
    (isoToEquiv (codomainIsoDep (λ i → equivToIso (factor i))))
  insert : (Label → G .fst) ≃ H.Πₖ k (Cup.Product.P X)
  insert = compEquiv vector (invEquiv P.coordinates)
  reads : (z : Label → G .fst) → P.read (insert .fst z) ≡ vector .fst z
  reads z = secEq P.coordinates (vector .fst z)
  module To (W : Pointed₀) (c : (i : F.Fin n) → X i →∙ W) where
    private
      active : (i : F.Fin n) (z : Label → G .fst) (e : Dec (k ≡ p i)) → H.Πₖ k W
      active i z (yes a) = H.action k (c i) (choose-factor (p i) (yes a) .fst (λ b → z (i , b)))
      active i z (no ne) = ST.∣ pt (Loops k W) ∣₂
      reduces : (i : F.Fin n) (z : Label → G .fst) (e : Dec (k ≡ p i)) → H.action k (c i)
        (choose-factor (p i) e .fst (λ b → z (i , b))) ≡ active i z e
      reduces i z (yes a) = refl
      reduces i z (no ne) = cong ST.∣_∣₂ (lift-map k (c i) .snd)
    coefficient : (z : Label → G .fst) (i : F.Fin n) → H.Πₖ k W
    coefficient z i = active i z (discreteℕ k (p i))
    component : (z : Label → G .fst) (i : F.Fin n) → H.action k (c i) (P.read (insert .fst z) i) ≡ coefficient z i
    component z i = cong (H.action k (c i)) (funExt⁻ (reads z) i) ∙ reduces i z (discreteℕ k (p i))
