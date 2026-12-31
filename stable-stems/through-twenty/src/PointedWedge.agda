{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointedWedge where

-- Universal property on pointed maps, including the basepoint paths.
-- At the level of classes this applies to reduced cohomology with
-- arbitrary coefficients and to any other pointed target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ∨→∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂)

private
  variable ℓ ℓ′ ℓ″ ℓ‴ : Level

module On (D : Pointed ℓ) (U : Pointed ℓ′) where
  W = D ⋁∙ₗ U
  left : D →∙ W
  left = inl , refl
  right : U →∙ W
  right = inr , sym (push tt)

  glue : {Y : Pointed ℓ″} → (D →∙ Y) → (U →∙ Y) → W →∙ Y
  glue = ∨→∙

  module _ {Y : Pointed ℓ″} where
    private
      cancel : {a b c : typ Y} (p : a ≡ c) (q : a ≡ b) →
        (refl ∙ p) ∙ sym (sym q ∙ p) ≡ q
      cancel p q = cong₂ _∙_ (sym (lUnit p)) (symDistr (sym q) p)
        ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

    abstract
      first : (x : D →∙ Y) (y : U →∙ Y) → glue x y ∘∙ left ≡ x
      first x y = ΣPathP (refl , sym (lUnit (snd x)))

      second : (x : D →∙ Y) (y : U →∙ Y) → glue x y ∘∙ right ≡ y
      second x y = ΣPathP (refl , cong (_∙ snd x) (symDistr (snd x) (sym (snd y)))
        ∙ sym (assoc (snd y) (sym (snd x)) (snd x))
        ∙ cong (snd y ∙_) (lCancel (snd x)) ∙ sym (rUnit (snd y)))

      rebuild : (f : W →∙ Y) → glue (f ∘∙ left) (f ∘∙ right) ≡ f
      rebuild f = ΣPathP (funExt (λ where
        (inl x) → refl
        (inr y) → refl
        (push tt i) j → cancel (snd f) (cong (fst f) (push tt)) j i)
        , sym (lUnit (snd f)))

      ext : (f g : W →∙ Y) → f ∘∙ left ≡ g ∘∙ left → f ∘∙ right ≡ g ∘∙ right → f ≡ g
      ext f g p q = sym (rebuild f) ∙ cong₂ glue p q ∙ rebuild g

      ext-right : (f g : W →∙ Y) (p : f ∘∙ left ≡ g ∘∙ left)
        (q : f ∘∙ right ≡ g ∘∙ right) (u : typ U) →
        cong (λ z → fst z (inr u)) (ext f g p q) ≡ cong (λ z → fst z u) q
      ext-right f g p q u = cong-∙ ev (sym (rebuild f)) (cong₂ glue p q ∙ rebuild g)
        ∙ sym (lUnit _) ∙ cong-∙ ev (cong₂ glue p q) (rebuild g) ∙ sym (rUnit _)
        where ev : (W →∙ Y) → typ Y
              ev z = fst z (inr u)

      classes : (f g : ST.∥ W →∙ Y ∥₂) →
        ST.map (_∘∙ left) f ≡ ST.map (_∘∙ left) g →
        ST.map (_∘∙ right) f ≡ ST.map (_∘∙ right) g → f ≡ g
      classes = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ2 (λ _ _ → ST.squash₂ _ _)))
        λ f g p q → T.rec2 (ST.squash₂ _ _) (λ h k → cong ∣_∣₂ (ext f g h k))
          (Iso.fun ST.PathIdTrunc₀Iso p) (Iso.fun ST.PathIdTrunc₀Iso q)

  module _ {Q : Pointed ℓ″} {Y : Pointed ℓ‴} (q : Q →∙ Y) (x : D →∙ Q) (y : U →∙ Q) where
    abstract
      natural : q ∘∙ glue x y ≡ glue (q ∘∙ x) (q ∘∙ y)
      natural = ext _ _ (∘∙-assoc q (glue x y) left ∙ cong (q ∘∙_) (first x y) ∙ sym (first _ _))
        (∘∙-assoc q (glue x y) right ∙ cong (q ∘∙_) (second x y) ∙ sym (second _ _))

      natural-right : (u : typ U) →
        cong (λ z → fst z (inr u)) natural ≡ refl
      natural-right u = ext-right _ _ _ a u
        ∙ cong-∙ ev (∘∙-assoc q (glue x y) right) (cong (q ∘∙_) (second x y) ∙ sym (second _ _))
        ∙ sym (lUnit _) ∙ cong-∙ ev (cong (q ∘∙_) (second x y)) (sym (second _ _)) ∙ sym (rUnit _)
        where
        ev : (U →∙ Y) → typ Y
        ev z = fst z u
        a : (q ∘∙ glue x y) ∘∙ right ≡ glue (q ∘∙ x) (q ∘∙ y) ∘∙ right
        a = ∘∙-assoc q (glue x y) right ∙ cong (q ∘∙_) (second x y) ∙ sym (second _ _)

      square : (p : D →∙ Y) (j : U →∙ Y) → q ∘∙ x ≡ p → q ∘∙ y ≡ j →
        q ∘∙ glue x y ≡ glue p j
      square p j a b = natural ∙ cong₂ glue a b

  abstract
    change : {Q : Pointed ℓ″} {Y : Pointed ℓ‴} (q : Q →∙ Y) (x : D →∙ Q) (y : U →∙ Q)
      (θ : Y →∙ Y) (p : D →∙ Y) (j : U →∙ Y) → q ∘∙ x ≡ θ ∘∙ p → q ∘∙ y ≡ θ ∘∙ j →
      q ∘∙ glue x y ≡ θ ∘∙ glue p j
    change q x y θ p j a b = square q x y (θ ∘∙ p) (θ ∘∙ j) a b ∙ sym (natural θ p j)

    change-right : {Q : Pointed ℓ″} {Y : Pointed ℓ‴} (q : Q →∙ Y) (x : D →∙ Q) (y : U →∙ Q)
      (θ : Y →∙ Y) (p : D →∙ Y) (j : U →∙ Y) (a : q ∘∙ x ≡ θ ∘∙ p) (b : q ∘∙ y ≡ θ ∘∙ j)
      (u : typ U) → cong (λ z → fst z (inr u)) (change q x y θ p j a b) ≡ cong (λ z → fst z u) b
    change-right {Y = Y} q x y θ p j a b u =
      cong-∙ ev (square q x y _ _ a b) (sym (natural θ p j))
      ∙ cong₂ _∙_ (cong-∙ ev (natural q x y) (cong₂ glue a b)
        ∙ cong (_∙ cong (λ z → fst z u) b) (natural-right q x y u) ∙ sym (lUnit _))
        (cong sym (natural-right θ p j u)) ∙ sym (rUnit _)
      where ev : (W →∙ Y) → typ Y
            ev z = fst z (inr u)
