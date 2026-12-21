{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangNull where

-- Project a nullhomotopy after pulling it back. The two operations
-- together can remove an ambiguity that neither removes separately.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
import HigherStems.TodaNullVariation as V

private
  abstract
    append : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
      (t : F b ≡ c) (p : x ≡ b) (r : b ≡ b) →
      cong F (p ∙ r) ∙ t ≡ (cong F p ∙ t) ∙ (sym t ∙ cong F r ∙ t)
    append F t p r = cong (_∙ t) (cong-∙ F p r) ∙ sym (assoc _ _ t)
      ∙ cong (cong F p ∙_) (sym (compPathl-cancel t (cong F r ∙ t)))
      ∙ assoc (cong F p) t (sym t ∙ cong F r ∙ t)

module For {A B C D : Pointed₀} (f : C →∙ D) (h : A →∙ B)
  (kills : (u : Susp∙ (typ B) →∙ C) →
   ∣ f ∘∙ (u ∘∙ suspFun∙ (fst h)) ∣₂ ≡ ∣ const∙ (Susp∙ (typ A)) D ∣₂) where
  private
    module U = V.Adjunct B C
    module W = V.Adjunct A D
    module L = V.Pre {D = C} h
    module R = V.Post A f
    l : const∙ B C ∘∙ h ≡ const∙ A C
    l = ΣPathP (refl , sym (rUnit refl))
    r = snd (post∘∙ A f)

  module At (g : B →∙ C) where
    Null = g ≡ const∙ B C
    Target = f ∘∙ (g ∘∙ h) ≡ const∙ A D

    private
      pull : Null → g ∘∙ h ≡ const∙ A C
      pull p = cong (_∘∙ h) p ∙ l
      both : Null → Target
      both p = cong (f ∘∙_) (pull p) ∙ r

      abstract
        same : (p q : Null) → ∣ both p ∣₂ ≡ ∣ both q ∣₂
        same p q = T.rec (ST.squash₂ _ _) (λ e → cong ∣_∣₂ (rUnit (both p)
          ∙ cong (both p ∙_) (sym e) ∙ sym (append (f ∘∙_) r (pull p) (L.loop (sym p ∙ q)))
          ∙ cong (λ z → cong (f ∘∙_) z ∙ r) (sym (append (_∘∙ h) l p (sym p ∙ q)))
          ∙ cong both (compPathl-cancel p q))) (W.null-loop (R.loop (L.loop (sym p ∙ q))) null)
          where
          null : ∣ W.map (R.loop (L.loop (sym p ∙ q))) ∣₂ ≡ ∣ const∙ _ _ ∣₂
          null = cong ∣_∣₂ (sym (R.natural (L.loop (sym p ∙ q))) ∙ cong (f ∘∙_) (L.natural (sym p ∙ q))) ∙ kills (U.map (sym p ∙ q))

    choose : ∣ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∥ Target ∥₂
    choose z = T.rec→Set ST.squash₂ (λ p → ∣ both p ∣₂) same (Iso.fun ST.PathIdTrunc₀Iso z)
