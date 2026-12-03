{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberFactorNull where

-- A specified square that factors through an identity arrow induces a
-- specified null cofiber map. The proof contracts the actual cofiber of
-- that identity, including its push paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberFunctor as F

module Construction {ℓ : Level} {A B C' D : Type ℓ}
  (f : A → B) (g : C' → D) (t : B → C') where

  private
    contraction : (x : cofib (idfun B)) → inl tt ≡ x
    contraction (inl tt) = refl
    contraction (inr b) = push b
    contraction (push b i) j = push b (i ∧ j)

    first : cofib∙ f →∙ cofib∙ (idfun B)
    first = C.cofiber-map∙ f (idfun B) f (idfun B) (λ _ → refl)

    second : cofib∙ (idfun B) →∙ cofib∙ g
    second = C.cofiber-map∙ (idfun B) g t (g ∘ t) (λ _ → refl)

    second-null : second ≡ const∙ (cofib∙ (idfun B)) (cofib∙ g)
    second-null = ΣPathP
      (funExt (λ x → sym (cong (second .fst) (contraction x))) , refl)

    composite : second ∘∙ first
      ≡ C.cofiber-map∙ f g (t ∘ f) (g ∘ t) (λ _ → refl)
    composite = F.Composition.cofiber-map-compose∙
      f (idfun B) g f (idfun B) (λ _ → refl) t (g ∘ t) (λ _ → refl)
      ∙ cong (C.cofiber-map∙ f g (t ∘ f) (g ∘ t))
          (funExt λ _ → sym (rUnit refl))

  factor-null : C.cofiber-map∙ f g (t ∘ f) (g ∘ t) (λ _ → refl)
    ≡ const∙ (cofib∙ f) (cofib∙ g)
  factor-null = sym composite ∙ cong (_∘∙ first) second-null
    ∙ ΣPathP (refl , sym (rUnit refl))

  private
    simple : cofib∙ f →∙ cofib∙ g
    simple .fst (inl tt) = inl tt
    simple .fst (inr x) = inr (g (t x))
    simple .fst (push x i) = push (t (f x)) i
    simple .snd = refl

    map-normalization : C.cofiber-map∙ f g (t ∘ f) (g ∘ t) (λ _ → refl) ≡ simple
    map-normalization = ΣPathP
      ((funExt λ
        { (inl tt) → refl
        ; (inr x) → refl
        ; (push x i) → λ j → rUnit (push (t (f x))) (~ j) i
        }) , refl)

    simple-contraction : (x : cofib f) → simple .fst x ≡ inl tt
    simple-contraction (inl tt) = refl
    simple-contraction (inr x) = sym (push (t x))
    simple-contraction (push x i) j = push (t (f x)) (i ∧ ~ j)

    simple-null : simple ≡ const∙ (cofib∙ f) (cofib∙ g)
    simple-null = ΣPathP (funExt simple-contraction , refl)

    direct-null : C.cofiber-map∙ f g (t ∘ f) (g ∘ t) (λ _ → refl)
      ≡ const∙ (cofib∙ f) (cofib∙ g)
    direct-null = map-normalization ∙ simple-null

    cone-path : (x : C') → Path (cofib g) (inl tt) (inr (g x))
    cone-path = push

    codomain : D → cofib g
    codomain = inr

    direct-codomain : (x : B)
      → (λ i → direct-null i .fst (inr x)) ≡ sym (cone-path (t x))
    direct-codomain x = cong-∙ (λ q → q .fst (inr x)) map-normalization simple-null
      ∙ sym (lUnit (sym (cone-path (t x))))

    NullWithCodomain : (b : B → D) (p : g ∘ t ≡ b) → Type ℓ
    NullWithCodomain b p = Σ[ H ∈
      (C.cofiber-map∙ f g (t ∘ f) b (λ x → sym (funExt⁻ p (f x)))
        ≡ const∙ (cofib∙ f) (cofib∙ g)) ]
      ((x : B) → (λ i → H i .fst (inr x))
        ≡ cong codomain (sym (funExt⁻ p x)) ∙ sym (cone-path (t x)))

    null-package : (b : B → D) (p : g ∘ t ≡ b) → NullWithCodomain b p
    null-package b p = J NullWithCodomain
      (direct-null , λ x → direct-codomain x ∙ lUnit (sym (cone-path (t x)))) p

  factor-homotopy-null : (b : B → D) (p : g ∘ t ≡ b)
    → C.cofiber-map∙ f g (t ∘ f) b (λ x → sym (funExt⁻ p (f x)))
      ≡ const∙ (cofib∙ f) (cofib∙ g)
  factor-homotopy-null b p = null-package b p .fst

  factor-homotopy-codomain : (b : B → D) (p : g ∘ t ≡ b) (x : B)
    → (λ i → factor-homotopy-null b p i .fst (inr x))
      ≡ cong codomain (sym (funExt⁻ p x)) ∙ sym (cone-path (t x))
  factor-homotopy-codomain b p = null-package b p .snd
