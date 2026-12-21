{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedFibre where

-- Postcomposition out of a suspension. If it hits every class one
-- dimension up, two lifts over the same map lie in the same component
-- of the total fibre. The map is allowed to move during the path.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import HigherStems.TodaNullVariation as V

private
  module Fibre {X Y : Type₀} (F : X → Y) where
    Total : Y → Type₀
    Total y = Σ[ u ∈ X ] F u ≡ y

    Joined : Y → X → Type₀
    Joined y u = (a b : F u ≡ y) → T.∥ Path (Total y) (u , a) (u , b) ∥₁

    abstract
      base : (x : X) {y : Y} (d : F x ≡ y) →
        ((v : y ≡ y) → T.∥ Σ[ u ∈ (x ≡ x) ] sym d ∙ cong F u ∙ d ≡ v ∥₁) →
        Joined y x
      base x = J (λ y d → ((v : y ≡ y) →
        T.∥ Σ[ u ∈ (x ≡ x) ] sym d ∙ cong F u ∙ d ≡ v ∥₁) → Joined y x) λ hit a b →
        T.map (λ { (u , t) → ΣPathP (u , compPath→Square {p = cong F u} {q = refl} {r = a} {s = b}
          (cong (_∙ b) (rUnit (cong F u) ∙ lUnit _ ∙ t)
            ∙ sym (assoc a (sym b) b) ∙ cong (a ∙_) (lCancel b))) }) (hit (a ∙ sym b))

      translate : {x : X} {y : Y} (m : X → X) (p : (u : X) → F (m u) ≡ F u) →
        Joined y x → Joined y (m x)
      translate {x} {y} m p joined a b = T.map (λ e →
        sym (back a) ∙ cong act e ∙ back b)
        (joined (sym (p x) ∙ a) (sym (p x) ∙ b))
        where
        act : Total y → Total y
        act (u , t) = m u , p u ∙ t
        back : (t : F (m x) ≡ y) → act (x , sym (p x) ∙ t) ≡ (m x , t)
        back t = ΣPathP (refl , (assoc (p x) (sym (p x)) t
          ∙ cong (_∙ t) (rCancel (p x)) ∙ sym (lUnit t)))

  remove : {X : Type₀} {x y : X} (d : x ≡ y) (r : x ≡ x) →
    sym d ∙ r ∙ d ≡ refl → r ≡ refl
  remove = J (λ y d → (r : _ ≡ _) → sym d ∙ r ∙ d ≡ refl → r ≡ refl)
    (λ r t → rUnit r ∙ lUnit _ ∙ t)

module Post (A : Pointed₀) {B C : Pointed₀} (h : B →∙ C) where
  W = Susp∙ (typ A)
  F : (W →∙ B) → W →∙ C
  F = h ∘∙_
  open Fibre F public using (Total; Joined)
  private
    module L = V.Adjunct A B
    module R = V.Adjunct A C
    module P = V.Post A h
    module U = V.Adjunct W B
    module V₁ = V.Adjunct W C
    module Q = V.Post W h
    module M = Fibre F
    module X = Iso L.comparison
    module Y = Iso R.comparison

    abstract
      shift : (x : W →∙ B) → F x ≡ const∙ _ _ →
        M.Joined (const∙ _ _) (const∙ _ _) → M.Joined (const∙ _ _) x
      shift x p at-zero = subst (M.Joined (const∙ _ _))
        (cong m (sym L.unit) ∙ cong (λ z → L.map (s ∙ z)) (X.ret refl)
          ∙ cong L.map (sym (rUnit s)) ∙ X.sec x) (M.translate m natural at-zero)
        where
        s : const∙ A B ≡ const∙ A B
        s = X.inv x
        m : (W →∙ B) → W →∙ B
        m u = L.map (s ∙ X.inv u)
        killed : cong (fst (post∘∙ A h)) s ≡ refl
        killed = remove (snd (post∘∙ A h)) (cong (fst (post∘∙ A h)) s) (sym (Y.ret (P.loop s))
          ∙ cong Y.inv (sym (P.natural s) ∙ cong F (X.sec x) ∙ p ∙ sym R.unit) ∙ Y.ret refl)
        natural : (u : W →∙ B) → F (m u) ≡ F u
        natural u = P.natural (s ∙ X.inv u)
          ∙ cong R.map (cong (λ r → sym (snd (post∘∙ A h)) ∙ r ∙ snd (post∘∙ A h))
            (cong-∙ (h ∘∙_) s (X.inv u) ∙ cong (_∙ cong (h ∘∙_) (X.inv u)) killed ∙ sym (lUnit _)))
          ∙ sym (P.natural (X.inv u)) ∙ cong F (X.sec u)

  Onto = (v : Susp∙ (typ W) →∙ C) →
    T.∥ Σ[ u ∈ S.∥ Susp∙ (typ W) →∙ B ∥₂ ] S.map (h ∘∙_) u ≡ S.∣ v ∣₂ ∥₁

  abstract
    joined : Onto → (x : W →∙ B) → Joined (const∙ _ _) x
    joined onto x a b = shift x a (M.base (const∙ _ _) (snd (post∘∙ W h)) hit) a b
      where
      module J₁ = Iso U.comparison
      module J₂ = Iso V₁.comparison
      hit : (v : const∙ W C ≡ const∙ W C) →
        T.∥ Σ[ u ∈ (const∙ W B ≡ const∙ W B) ] Q.loop u ≡ v ∥₁
      hit v = T.rec T.squash₁ (λ { (u , p) → choose u p }) (onto (V₁.map v))
        where
        choose : (u : S.∥ Susp∙ (typ W) →∙ B ∥₂) → S.map (h ∘∙_) u ≡ S.∣ V₁.map v ∣₂ →
          T.∥ Σ[ t ∈ (const∙ W B ≡ const∙ W B) ] Q.loop t ≡ v ∥₁
        choose = S.elim (λ _ → Cubical.Foundations.HLevels.isSetΠ (λ _ → isProp→isSet T.squash₁))
          λ u p → T.map (λ w → J₁.inv u , sym (J₂.ret (Q.loop (J₁.inv u)))
            ∙ cong J₂.inv (sym (Q.natural (J₁.inv u)) ∙ cong (h ∘∙_) (J₁.sec u) ∙ w)
            ∙ J₂.ret v) (Iso.fun S.PathIdTrunc₀Iso p)
