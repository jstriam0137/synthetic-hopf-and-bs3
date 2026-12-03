{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.FactorNullSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (north; south; merid; suspFun)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberFactorNull as N

module At {ℓ : Level} {A B D E : Type ℓ} (f : A → B) (g : D → E) (t : B → D) where
  private module F = N.Construction f g t
  private
    δ = C.connecting g
    U = cofib∙ f
    V = cofib∙ g
    bottom = g ∘ t
    raw : (b : B → E) (p : bottom ≡ b) → U →∙ V
    raw b p = C.cofiber-map∙ f g (t ∘ f) b (λ a → sym (funExt⁻ p (f a)))
    direct : U →∙ V
    direct .fst (inl tt) = inl tt
    direct .fst (inr b) = inr (bottom b)
    direct .fst (push a i) = push (t (f a)) i
    direct .snd = refl
    Package : (b : B → E) (p : bottom ≡ b) → Type ℓ
    Package b p = Σ[ H ∈ (raw b p ≡ const∙ U V) ]
      ((x : B) → (λ i → H i .fst (inr x)) ≡ cong inr (sym (funExt⁻ p x)) ∙ sym (push (t x)))
    at-base : Σ[ h ∈ (raw bottom refl ≡ const∙ U V) ] (transport refl h ≡ F.factor-homotopy-null bottom refl)
    at-base = _ , refl
    N₀ = at-base .fst
    -- Read the concrete normalization and contraction of the checked factor-null.
    parts : Σ[ m ∈ (U →∙ V) ] Σ[ r ∈ (raw bottom refl ≡ m) ] Σ[ s ∈ (m ≡ const∙ U V) ] (r ∙ s ≡ N₀)
    parts = _ , _ , _ , refl
    read : (x : typ U) → (U →∙ V) → Cubical.HITs.Susp.Base.Susp D
    read x m = δ (m .fst x)
    suspended : typ U → Cubical.HITs.Susp.Base.Susp D
    suspended x = suspFun (t ∘ f) (C.connecting f x)
  trim : (b : B → E) (p : bottom ≡ b) (x : typ U) → read x (raw b p) ≡ suspended x
  trim b p (inl tt) = refl
  trim b p (inr _) = refl
  trim b p (push a i) j = δ (compPath-filler (push (t (f a))) (cong inr (funExt⁻ p (f a))) (~ j) i)
  cone : (x : typ U) → suspended x ≡ north
  cone (inl tt) = refl
  cone (inr x) = sym (merid (t x))
  cone (push a i) j = merid (t (f a)) (i ∧ ~ j)
  private
    -- Pointwise computation on the native private map, including its whole push.
    mid : (x : typ U) → read x (parts .fst) ≡ suspended x
    mid (inl tt) = refl
    mid (inr _) = refl
    mid (push a i) = refl
    left : (x : typ U) → PathP (λ i → read x (raw bottom refl) ≡ mid x i) (cong (read x) (parts .snd .fst)) (trim bottom refl x)
    left (inl tt) = refl
    left (inr _) = refl
    left (push a i) = refl
    right : (x : typ U) → PathP (λ i → mid x i ≡ north) (cong (read x) (parts .snd .snd .fst)) (cone x)
    right (inl tt) = refl
    right (inr _) = refl
    right (push a i) = refl
    start : (x : typ U) → cong (read x) (F.factor-homotopy-null bottom refl) ≡ trim bottom refl x ∙ cone x
    start x = cong (cong (read x)) (sym (at-base .snd) ∙ transportRefl N₀ ∙ sym (parts .snd .snd .snd))
      ∙ cong-∙ (read x) (parts .snd .fst) (parts .snd .snd .fst)
      ∙ (λ i → left x i ∙ right x i)
  abstract
    computes : (b : B → E) (p : bottom ≡ b) (x : typ U) →
      cong (read x) (F.factor-homotopy-null b p) ≡ trim b p x ∙ cone x
    computes = λ b → J (λ b p → (x : typ U) → cong (read x) (F.factor-homotopy-null b p) ≡ trim b p x ∙ cone x) start
