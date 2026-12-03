{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteWeightRowRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ∸-≤)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.FinSet.Base using (isFinOrd)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as Fin
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import HopfInvariantOne.Algebra.FiniteWeightRows as Rows

module At (M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (D : ℕ)
  (X : ℕ → ℕ → Type₀) (read : (s t : ℕ) → t ≤ D → X s t → Rows.At.Row M finite weight s t → ℤ/2 .fst)
  (one : X 0 0) (start : (le : 0 ≤ D) (r : Rows.At.Row M finite weight 0 0) → read 0 0 le one r ≡ fone) where
  module R = Rows.At M finite weight
  module S (s t : ℕ) = R.Step s t
  module J (s t : ℕ) = S.C s t
  bound : ∀ s t (le : t ≤ D) (i : F.Fin (J.count s t)) → J.left s t i ≤ D
  bound s t le i = ≤-trans (∸-≤ t (J.right s t i)) le
  module From (join : (s t : ℕ) → t ≤ D → (i : F.Fin (J.count s t)) → X s (J.left s t i) → X (suc s) t)
    (hit : ∀ s t (le : t ≤ D) (u : R.Row (suc s) t) →
      let j = S.drop s t u .fst in (x : X s (J.left s t j)) → read (suc s) t le (join s t le j x) u ≡ read s (J.left s t j) (bound s t le j) x (S.drop s t u .snd))
    (miss : ∀ s t (le : t ≤ D) (u : R.Row (suc s) t) (i : F.Fin (J.count s t)) → ¬ (i ≡ S.drop s t u .fst) →
      (x : X s (J.left s t i)) → read (suc s) t le (join s t le i x) u ≡ fzero) where
    class : ∀ s t (le : t ≤ D) → R.Row s t → X s t
    class zero zero le r = one
    class zero (suc t) le r = Empty.rec (R.no-row t r)
    class (suc s) t le r = join s t le i (class s (J.left s t i) (bound s t le i) (S.drop s t r .snd))
      where i = S.drop s t r .fst
    selected : ∀ s t (le : t ≤ D) (u : R.Row s t) → read s t le (class s t le u) u ≡ fone
    selected zero zero le u = start le u
    selected zero (suc t) le u = Empty.rec (R.no-row t u)
    selected (suc s) t le u = hit s t le u _ ∙ selected s (J.left s t i) (bound s t le i) (S.drop s t u .snd)
      where i = S.drop s t u .fst
    missing : ∀ s t (le : t ≤ D) (u v : R.Row s t) → ¬ (v ≡ u) → read s t le (class s t le v) u ≡ fzero
    missing zero zero le u v ne = Empty.rec (ne (sym (R.empty-row .snd v) ∙ R.empty-row .snd u))
    missing zero (suc t) le u v ne = Empty.rec (R.no-row t u)
    missing (suc s) t le u v ne = go (L.drop v) (λ e → ne (sym (retEq L.split v) ∙ cong (invEq L.split) e ∙ retEq L.split u))
      where
      module L = S s t
      j = L.drop u .fst
      go : (w : L.Tail) → ¬ (w ≡ L.drop u) →
        read (suc s) t le (join s t le (w .fst) (class s (J.left s t (w .fst)) (bound s t le (w .fst)) (w .snd))) u ≡ fzero
      go (i , x) absent with Fin.discreteFin i j
      ... | no ne = miss s t le u i ne _
      ... | yes e = J (λ i _ → (x : R.Row s (J.left s t i)) → ¬ ((i , x) ≡ L.drop u) →
        read (suc s) t le (join s t le i (class s (J.left s t i) (bound s t le i) x)) u ≡ fzero)
        (λ x off → hit s t le u _ ∙ missing s (J.left s t j) (bound s t le j) (L.drop u .snd) x (λ p → off (cong (j ,_) p))) (sym e) x absent
