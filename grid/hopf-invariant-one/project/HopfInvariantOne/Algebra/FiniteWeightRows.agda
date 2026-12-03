{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteWeightRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinSet.Base using (isFinOrd)
import HopfInvariantOne.Algebra.FiniteWeightColumns as Columns

module At (M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) where
  total : ∀ {s} → V.Vec M s → ℕ
  total V.[] = 0
  total (m V.∷ ms) = weight m + total ms
  Row : ℕ → ℕ → Type₀
  Row s d = Σ[ ms ∈ V.Vec M s ] total ms ≡ d
  empty-row : isContr (Row 0 0)
  empty-row .fst = V.[] , refl
  empty-row .snd (V.[] , e) = Σ≡Prop (λ _ → isSetℕ _ _) refl
  no-row : ∀ d → Row 0 (suc d) → Empty.⊥
  no-row d (V.[] , e) = znots e
  module Step (s d : ℕ) where
    module C = Columns.At M finite weight d
    Tail = Σ[ i ∈ F.Fin C.count ] Row s (C.left i)
    head-ok : (m : M) (ms : V.Vec M s) → weight m + total ms ≡ d → weight m ≤ d
    head-ok m ms e = total ms , +-comm (total ms) (weight m) ∙ e
    drop : Row (suc s) d → Tail
    drop (m V.∷ ms , e) = i , ms , sym (∸+ (total ms) (weight m)) ∙ cong₂ _∸_ e (sym (cong weight eq))
      where
      v : C.Eligible
      v = m , head-ok m ms e
      i = invEq C.labels v
      eq : C.mask i ≡ m
      eq = cong fst (secEq C.labels v)
    prepend : Tail → Row (suc s) d
    prepend (i , ms , e) = C.mask i V.∷ ms , cong (C.right i +_) e ∙ +-comm (C.right i) (C.left i) ∙ ≤-∸-+-cancel (C.labels .fst i .snd)
    split : Row (suc s) d ≃ Tail
    split = isoToEquiv (iso drop prepend sec ret)
      where
      sec : (u : Tail) → drop (prepend u) ≡ u
      sec (i , ms , e) = ΣPathP (eq , ΣPathP (refl , isProp→PathP (λ t → isSetℕ (total ms) (C.left (eq t))) _ _))
        where eq = cong (invEq C.labels) (Σ≡Prop (λ _ → isProp≤) refl) ∙ retEq C.labels i
      ret : (v : Row (suc s) d) → prepend (drop v) ≡ v
      ret (m V.∷ ms , e) = Σ≡Prop (λ _ → isSetℕ _ _) (cong (λ a → a V.∷ ms) (cong fst (secEq C.labels (m , head-ok m ms e))))
