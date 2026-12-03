{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalCupRowShift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; injSuc; inj-m+; _∸_; isSetℕ; discreteℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc; pred-≤-pred)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import HopfInvariantOne.Geometry.FiniteExternalCupBinaryBasis as Binary
open PlusBis

module One (Y : Type₀) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → p i +' q i ≡ d)
  (rep : (i : F.Fin n) → Y → EM ℤ/2 (q i))
  (raised : (i : F.Fin n) → suc (p i) +' q i ≡ suc d) where
  module L = Binary.At Y d n p q degree rep
  module H = Binary.At Y (suc d) n (λ i → suc (p i)) q raised rep

  module Row (k : ℕ) (u : k ≤ d) (v : suc k ≤ suc d) where
    module A = L.In k u
    module B = H.In (suc k) v
    private
      down : H.Row.Scalars (suc k) ≃ L.Row.Scalars k
      down = isoToEquiv (iso (λ z j → z (j .fst , cong suc (j .snd))) (λ z j → z (j .fst , injSuc (j .snd)))
        (λ z → funExt λ j → cong z (Σ≡Prop (λ _ → isSetℕ _ _) refl))
        (λ z → funExt λ j → cong z (Σ≡Prop (λ _ → isSetℕ _ _) refl)))
      same : (z : H.Row.Scalars (suc k)) (i : F.Fin n) → B.terms z i ≡ A.terms (down .fst z) i
      same z i = cases (discreteℕ k (p i))
        where
        cases : Dec (k ≡ p i) → B.terms z i ≡ A.terms (down .fst z) i
        cases (no ne) = B.when-missing z i (λ e → ne (injSuc e)) ∙ sym (A.when-missing (down .fst z) i ne)
        cases (yes a) = B.when-present z i (cong suc a) aligned ∙ sym (A.when-present (down .fst z) i a aligned)
          where
          aligned : q i ≡ d ∸ k
          aligned = inj-m+ {m = k} (sym (+'≡+ k (q i)) ∙ cong (λ t → t +' q i) a ∙ degree i ∙ sym A.complement ∙ +'≡+ k A.h)

    preserves : isEquiv A.synthesis → isEquiv B.synthesis
    preserves old = subst isEquiv (funExt λ z → sym (cong (L.Ch.S.total-class A.h n) (funExt (same z))))
      (compEquiv down (A.synthesis , old) .snd)

module Window (Y : Type₀) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → p i +' q i ≡ d)
  (rep : (i : F.Fin n) → Y → EM ℤ/2 (q i)) where
  module L = Binary.At Y d n p q degree rep
  left : ℕ → F.Fin n → ℕ
  left r i = r + suc (p i)
  total : ℕ → ℕ
  total r = r + suc d
  grade : (r : ℕ) (i : F.Fin n) → left r i +' q i ≡ total r
  grade zero i = sym (+'-suc (p i) (q i)) ∙ cong suc (degree i)
  grade (suc r) i = sym (+'-suc (left r i) (q i)) ∙ cong suc (grade r i)
  module High (r : ℕ) = Binary.At Y (total r) n (left r) q (grade r) rep
  high : (r k : ℕ) (b : k ≤ d) (u : r + suc k ≤ total r) → isEquiv (L.In.synthesis k b) → isEquiv (High.In.synthesis r (r + suc k) u)
  high zero k b u = One.Row.preserves Y d n p q degree rep (grade zero) k b u
  high (suc r) k b u h = One.Row.preserves Y (total r) n (left r) q (grade r) rep (grade (suc r)) (r + suc k)
    (pred-≤-pred u) u (high r k b (pred-≤-pred u) h)
