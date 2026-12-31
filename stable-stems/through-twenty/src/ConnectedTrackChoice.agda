{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConnectedTrackChoice where

-- A representative of a selected component together with a track
-- to the prescribed image is unique up to connected choice if the
-- next homotopy map is onto. Any set-valued construction on these
-- pairs then has a well-defined value.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; lCancel; assoc; rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open S using (∣_∣₂; ∥_∥₂)

Covers : {A B : Type₀} → (A → B) → Type₀
Covers {A} f = (a : A) → isSurjection (cong {x = a} {y = a} f)

abstract
  compose : {A B C : Type₀} (f : A → B) (g : B → C) →
    Covers f → Covers g → Covers (g ∘ f)
  compose f g u v a p = T.rec T.squash₁ (λ { (r , e) →
    T.map (λ { (q , t) → q , cong (cong g) t ∙ e }) (u a r) }) (v (f a) p)

module At {A B : Type₀} (f : A → B) (u : Covers f) {Z : Type₀} (s : isSet Z)
    (b : B) (h : (a : A) → f a ≡ b → Z) where
  private
    Solution : ∥ A ∥₂ → Type₀
    Solution z = Σ[ x ∈ A ] Σ[ _ ∈ ∣ x ∣₂ ≡ z ] f x ≡ b
    abstract
      same : (a : A) (p q : f a ≡ b) → h a p ≡ h a q
      same a p q = T.rec (s _ _) (λ { (r , t) →
        cong (h a) (rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc _ _ _
          ∙ cong (_∙ q) (sym t)) ∙ (λ i → h (r i) ((λ j → f (r (i ∨ j))) ∙ q))
          ∙ cong (h a) (sym (lUnit q)) }) (u a (p ∙ sym q))

      agrees : (a c : A) → a ≡ c → (p : f a ≡ b) (q : f c ≡ b) → h a p ≡ h c q
      agrees a c = J (λ d _ → (p : f a ≡ b) (q : f d ≡ b) → h a p ≡ h d q) (same a)

  abstract
    choose : (a : ∥ A ∥₂) → S.map f a ≡ ∣ b ∣₂ → Z
    choose a p = T.rec→Set s (λ { (x , _ , q) → h x q }) coherent (exists a p)
      where
      exists : (z : ∥ A ∥₂) → S.map f z ≡ ∣ b ∣₂ → T.∥ Solution z ∥₁
      exists = S.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁)))
        λ x e → T.map (λ q → x , refl , q) (Iso.fun S.PathIdTrunc₀Iso e)
      coherent : (x y : Solution a) → h (fst x) (snd (snd x)) ≡ h (fst y) (snd (snd y))
      coherent (x , r , p) (y , t , q) = T.rec (s _ _) (λ l → agrees x y l p q)
        (Iso.fun S.PathIdTrunc₀Iso (r ∙ sym t))
