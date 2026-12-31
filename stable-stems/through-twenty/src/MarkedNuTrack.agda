{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedNuTrack where

-- Only the homotopy class of the first-stage lift of ν matters.
-- The matching equation contributes no component, since the first
-- Adams layer has no coordinate in degree 50.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import SteenrodChains using (shift)
open import StableProfiles using (P1)
open import MarkedAdjointBoundary using (Σ₊)
open import MarkedHighNull using (B)
import MarkedHighNull
import MarkedSecondLayer as Layer
import FiniteLayerTrack
open ST using (∣_∣₂)

degree : Fin 6 → ℕ
degree i = 44 + shift P1 (fst i)

private
  skip : (i : Fin 6) → ¬ (degree i ≡ 49)
  skip (0 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (3 , refl) q
  skip (1 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (2 , refl) q
  skip (2 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (0 , refl) q
  skip (3 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (2 , refl) (sym q)
  skip (4 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (10 , refl) (sym q)
  skip (5 , tt) = λ q → Cubical.Data.Nat.Order.<→≢ (26 , refl) (sym q)

module First = FiniteLayerTrack.At degree 48 skip
open First public using (L)

module Along {X : Pointed₀} (q : X →∙ L) (v : Σ₊ (Σ₊ B) →∙ L)
  (p : fiber∙ q →∙ Layer.L) (o : fiber∙ p →∙ Layer.O) where
  open MarkedHighNull.Given q v p o public

  Matching = Σ[ ν ∈ (S₊∙ 49 →∙ X) ] Test ν

  abstract
    same : (r s : Matching) → ∣ fst r ∣₂ ≡ ∣ fst s ∣₂ → T.∥ r ≡ s ∥₁
    same (a , e) (b , f) u = T.rec T.squash₁ (λ v → compare b v f) (Iso.fun ST.PathIdTrunc₀Iso u)
      where
      compare : (c : S₊∙ 49 →∙ X) → a ≡ c → (h : Test c) → T.∥ Path Matching (a , e) (c , h) ∥₁
      compare c t = J (λ d r → (h : Test d) → T.∥ Path Matching (a , e) (d , h) ∥₁)
        (λ h → T.map (cong (a ,_)) (First.unique _ _ e h)) t

    independent : (a b : S₊∙ 49 →∙ X) (e : Test a) (f : Test b) →
      ∣ a ∣₂ ≡ ∣ b ∣₂ → ∣ At.null a e ∣₂ ≡ ∣ At.null b f ∣₂
    independent a b e f u = T.rec (ST.squash₂ _ _)
      (cong (λ r → ∣ At.null (fst r) (snd r) ∣₂)) (same (a , e) (b , f) u)
