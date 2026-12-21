{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicNullComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; symDistr)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
import HigherStems.TodaNullVariation as Variation

-- Precomposition can remove ambiguity even before evaluating a Toda bracket.
-- Nullhomotopies below are retained up to pointed homotopy rel endpoints.
module On {A B D : Pointed₀} (h : A →∙ B)
  (kills : (u : Susp∙ (typ B) →∙ D) →
     ∣ u ∘∙ suspFun∙ (fst h) ∣₂ ≡ ∣ const∙ (Susp∙ (typ A)) D ∣₂) where
  private
    module V = Variation.Pre {D = D} h
    module W = Variation.Adjunct A D
    F : (B →∙ D) → (A →∙ D)
    F u = u ∘∙ h
    e : F (const∙ B D) ≡ const∙ A D
    e = ΣPathP (refl , sym (rUnit refl))

  module At (f : B →∙ D) where
    Null = f ≡ const∙ B D
    Pull = ∥ F f ≡ const∙ A D ∥₂
    pull : Null → Pull
    pull p = ∣ cong F p ∙ e ∣₂

    private
      abstract
        same : (p q : Null) → pull p ≡ pull q
        same p q = T.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂ (equal r))
          (W.null-loop (V.loop (sym p ∙ q))
            (cong ∣_∣₂ (V.natural (sym p ∙ q)) ∙ kills _))
          where
          s t : F f ≡ const∙ A D
          s = cong F p ∙ e
          t = cong F q ∙ e
          equal : V.loop (sym p ∙ q) ≡ refl → s ≡ t
          equal r = rUnit s ∙ cong (s ∙_) (sym z)
            ∙ assoc s (sym s) t ∙ cong (_∙ t) (rCancel s) ∙ sym (lUnit t)
            where
            z : sym s ∙ t ≡ refl
            z = cong (_∙ t) (symDistr (cong F p) e)
              ∙ sym (assoc (sym e) (sym (cong F p)) t)
              ∙ cong (sym e ∙_) (assoc (sym (cong F p)) (cong F q) e)
              ∙ cong (λ u → sym e ∙ u ∙ e) (sym (cong-∙ F (sym p) q)) ∙ r

    choose : ∣ f ∣₂ ≡ ∣ const∙ B D ∣₂ → Pull
    choose z = T.rec→Set ST.squash₂ pull same (Iso.fun ST.PathIdTrunc₀Iso z)

    agrees : (z : ∣ f ∣₂ ≡ ∣ const∙ B D ∣₂) (p : Null) → choose z ≡ pull p
    agrees z p = cong (T.rec→Set ST.squash₂ pull same) (T.squash₁ _ T.∣ p ∣₁)

module Unique {A D : Pointed₀} (c : isContr ∥ Susp∙ (typ A) →∙ D ∥₂)
  (f : A →∙ D) where
  Null = f ≡ const∙ A D
  private
    module W = Variation.Adjunct A D
    abstract
      same : (p q : Null) → ∣ p ∣₂ ≡ ∣ q ∣₂
      same p q = T.rec (ST.squash₂ _ _)
        (λ r → cong ∣_∣₂ (rUnit p ∙ cong (p ∙_) (sym r)
          ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)))
        (W.null-loop (sym p ∙ q) (isContr→isProp c _ _))

  canonical : ∣ f ∣₂ ≡ ∣ const∙ A D ∣₂ → ∥ Null ∥₂
  canonical z = T.rec→Set ST.squash₂ ∣_∣₂ same (Iso.fun ST.PathIdTrunc₀Iso z)

  agrees : (z : ∣ f ∣₂ ≡ ∣ const∙ A D ∣₂) (p : Null) → canonical z ≡ ∣ p ∣₂
  agrees z p = cong (T.rec→Set ST.squash₂ ∣_∣₂ same) (T.squash₁ _ T.∣ p ∣₁)
