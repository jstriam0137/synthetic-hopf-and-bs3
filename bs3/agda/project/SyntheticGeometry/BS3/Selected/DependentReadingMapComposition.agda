{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingMapComposition where

-- The original inverse sequential transport word is exactly the reader
-- obtained by mapping a whole reading and composing the second one.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data

module Construction {ℓA ℓB ℓD ℓC : Level} {A : Type ℓA} {D : Type ℓD}
  (B : A → Type ℓB) (C : D → Type ℓC) (e : A → D)
  (f : (a : A) → B a → C (e a))
  {x y : A} {z : D} (p : x ≡ y) (q : e y ≡ z)
  (a : B x) (b : B y) (c : C z)
  (α : subst B p a ≡ b) (β : subst C q (f y b) ≡ c) where
  module M = Data.Mapping B C e f
  module T = Data.Family C

  correction : subst C (cong e p) (f x a) ≡ f y (subst B p a)
  correction = substCommSlice B (C ∘ e) f p a
  map-part = cong (subst C q) (sym correction)
  composite = substComposite C (cong e p) q (f x a)
  old = map-part ∙ sym composite
  along = cong (subst C q ∘ f y) α
  γ : subst C (cong e p ∙ q) (f x a) ≡ c
  γ = sym old ∙ along ∙ β

  sequential : T.Data (e x , f x a) (z , c)
  sequential = cong e p ∙ q , γ

  private
    collect : composite ∙ (sym map-part ∙ along) ∙ β ≡ γ
    collect = cong (composite ∙_) (sym (assoc (sym map-part) along β))
      ∙ assoc composite (sym map-part) (along ∙ β)
      ∙ cong (_∙ (along ∙ β)) (sym (symDistr map-part (sym composite)))
    cell : composite ∙ cong (subst C q) (correction ∙ cong (f y) α) ∙ β ≡ γ
    cell = cong (λ r → composite ∙ r ∙ β)
        (congFunct (subst C q) correction (cong (f y) α))
      ∙ collect

  comparison : T.compose (M.map (p , α)) (q , β) ≡ sequential
  comparison i .fst = cong e p ∙ q
  comparison i .snd = cell i
