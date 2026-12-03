{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarWeightedRowChart where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
import HopfInvariantOne.Algebra.ColoredCobarHomogeneousRows as Rows
import HopfInvariantOne.Algebra.ColoredCobarWeightIndices as Ind
import HopfInvariantOne.Algebra.FiniteCochainBiweight as Bi

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m k t : ℕ)
  (d : ℕ → Bool) (exact : ∀ r → d (suc r) ≡ (r ≡ᵇ k)) where
  module R = Rows.At A weight combine preserves V twice m
  module S = R.Tests d (_≡ᵇ t)
  module I = Ind.At A weight V m k t d exact
  module F = Bi.Fixed R.O.C (R.O.degreeC d) (R.O.weightC (_≡ᵇ t))
  row : AbGroupEquiv F.group (I.T.Rows m k)
  row = compGroupEquiv S.equivalence I.reindex
  on-word : ∀ u p z → row .fst .fst u p z ≡ R.M.read (u .fst) (k , p , z .fst)
  on-word u p z = refl

  private
    closed : (u : F.Coeff) (p : Subset m (suc k)) → ∀ us → S.S.gate ((I.T.weight-of us) ≡ᵇ t) (R.M.read (u .fst) (k , p , us)) ≡ R.M.read (u .fst) (k , p , us)
    closed u p us = sym (S.second (u .fst) (k , p , us)) ∙ cong (λ x → R.M.read x (k , p , us)) (u .snd .snd)
    outside : ∀ b v → (b ≡ true → Empty.⊥) → S.S.gate b v ≡ v → AbGroupStr.0g (V .snd) ≡ v
    outside false v ne eq = eq
    outside true v ne eq = Empty.rec (ne refl)
  full : (u : F.Coeff) (p : Subset m (suc k)) → ∀ us → I.T.extend (row .fst .fst u p) us ≡ R.M.read (u .fst) (k , p , us)
  full u p us with discreteℕ (I.T.weight-of us) t
  ... | yes e = on-word u p (us , e)
  ... | no ne = outside ((I.T.weight-of us) ≡ᵇ t) _ (λ pr → ne (Ind.eq-nat pr)) (closed u p us)
