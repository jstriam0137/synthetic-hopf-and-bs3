{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupKunnethAxis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (typ; Pointed₀)
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as C
import HopfInvariantOne.Geometry.FiniteExternalCupKunneth as K

private
  same : {n : ℕ} (X : F.Fin n → Pointed₀) (i : F.Fin n) (a : typ (X i)) → C.put X i a i ≡ a
  same X F.zero a = refl
  same X (F.suc i) a = same (λ j → X (F.suc j)) i a
  other : {n : ℕ} (X : F.Fin n → Pointed₀) (i j : F.Fin n) (dist : i ≡ j → ⊥) (a : typ (X i)) → C.put X i a j ≡ X j .snd
  other X F.zero F.zero dist a = Cubical.Data.Empty.rec (dist refl)
  other X F.zero (F.suc j) dist a = refl
  other X (F.suc i) F.zero dist a = refl
  other X (F.suc i) (F.suc j) dist a = other (λ l → X (F.suc l)) i j (λ e → dist (cong F.suc e)) a

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i PlusBis.+' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) (A : Type₀) where
  G = Ring→AbGroup R
  module M = K.At Y R d n p q degree basis using (module Cup; module Over)
  module T = M.Over A using (coefficients; comparison; represents; external)
  module Cup = M.Cup
  single : (i : F.Fin n) → coHom (p i) G A → T.coefficients
  single i a j = ST.map (λ f x → C.put Cup.X i (f x) j) a
  basic : (i : F.Fin n) → coHom (p i) G A → coHom d G (A × Y)
  basic i = ST.map λ f z → Cup.column i .fst (f (z .fst)) (z .snd)
  represents : (i : F.Fin n) (a : coHom (p i) G A) → T.external (single i a) ≡ basic i a
  represents i = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    T.represents (λ j x → C.put Cup.X i (f x) j)
    ∙ cong ST.∣_∣₂ (funExt λ z → funExt⁻ (Cup.S.unroll Cup.X Cup.column i (f (z .fst))) (z .snd))
  reads : (eq : isEquiv (Cup.Φ .fst)) (i : F.Fin n) (a : coHom (p i) G A) → invEq (T.comparison eq) (basic i a) ≡ single i a
  reads eq i a = cong (invEq (T.comparison eq)) (sym (represents i a)) ∙ retEq (T.comparison eq) (single i a)
  on : (i : F.Fin n) (a : coHom (p i) G A) → single i a i ≡ a
  on i = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ x → same Cup.X i (f x))
  off : (i j : F.Fin n) → (i ≡ j → ⊥) → (a : coHom (p i) G A) → single i a j ≡ 0ₕ (p j)
  off i j ne = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ x → other Cup.X i j ne (f x))
